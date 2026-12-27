import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s25643 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473791) (lf 90119) (lf 90119)) (node (lf 15637749925) (lf 8412697181293080428596) (lf 15637749925) (lf 15637749925)) (node (lf 14698504331) (lf 1022413883576811558) (lf 14698504331) (lf 14698504331)) (node (lf 9445818463007429755056) (lf 140750239547452) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1812045835) (lf 1080966172666970117) (lf 1812045835) (lf 1812045835)) (node (lf 132503030833321) (lf 1144016568389845050) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232641372183) (lf 1022439174357893188) (lf 52232641372183) (lf 52232641372183)) (lf 16376496348)) (node (node (lf 10268876947) (lf 1144039658604183652) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925142) (lf 8412697199984778100822) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376104017) (lf 7674584206371291693076) (lf 6376104017) (lf 6376104017)) (lf 3359011)) (node (node (lf 12819030159) (lf 7527082325669036064814) (lf 12819030159) (lf 12819030159)) (node (lf 140750240546992) (lf 1022413882368851988) (lf 140750240546992) (lf 140750240546992)) (node (lf 109412288176133264657432618) (lf 792723698397610020) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375445))) (node (node (node (lf 1204363) (lf 94567060668460) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 8412553067204515938358) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 1022424879364341808) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 1153029269497610302) (lf 2023635) (lf 2023635))) (node (node (lf 9887797105876965343236) (lf 1080976068271767559) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12148170915) (lf 1035930176930496570) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571222) (lf 17181728984) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249067249)) (node (node (lf 1677910037) (lf 139646903238776) (lf 1677910037) (lf 1677910037)) (node (lf 833265998702641304) (lf 1080983765390327898) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 57731139018789) (lf 999917874464931860) (lf 57731139018789) (lf 57731139018789)) (lf 3408175)) (node (node (lf 12013854883) (lf 8855274920576303972398) (lf 12013854883) (lf 12013854883)) (node (lf 125907571876035) (lf 1022413882503069718) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315693645) (lf 7674728330355460833316) (lf 7315693645) (lf 7315693645)) (lf 3318163))) (node (node (node (lf 188423) (lf 819754097153851444) (lf 188423) (lf 188423)) (node (lf 1062946280693858444) (lf 1144014369366589494) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7583965263) (lf 1044959920468590648) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 140751985475652) (lf 2023543) (lf 2023543))) (node (node (lf 5435957263) (lf 8926462030) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337380) (lf 8412697194487219961932) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 104576584816600607743361050) (lf 118756651532300) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293449)) (node (node (lf 1270064574753816586) (lf 8043618180232095678508) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 173726931255340) (lf 1022401787203895308) (lf 173726931255340) (lf 173726931255340)) (node (lf 9076870068535266394310) (lf 1153035863883120662) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277113)) (node (node (lf 30239724216359) (lf 9371972905825460846638) (lf 30239724216359) (lf 30239724216359)) (node (lf 963880284776317062) (lf 1022424877887946778) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584211023) (lf 8117504232420335550502) (lf 7584211023) (lf 7584211023)) (lf 3309929))) (node (node (node (lf 1187975) (lf 100064484245558) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651726) (lf 9371981917422762115126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 127558583386172) (lf 6107619411) (lf 6107619411)) (node (lf 16577650871) (lf 999920078051590236) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 1080983764853276677) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930791) (lf 1080981565829988430) (lf 34638441930791) (lf 34638441930791)) (node (lf 1826911) (lf 972868788506902542) (lf 1826911) (lf 1826911)) (lf 3293461)) (node (node (lf 120409073868947) (lf 9371909854331165917228) (lf 120409073868947) (lf 120409073868947)) (node (lf 2089151) (lf 1022399588314824718) (lf 2089151) (lf 2089151)) (node (lf 132506789404841) (lf 120952453562400) (lf 132506789404841) (lf 132506789404841)) (lf 3195205)) (node (node (lf 2751782949) (lf 837768494790950964) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 127558583386144) (lf 14564270277) (lf 14564270277)) (node (lf 62129856913457) (lf 990910677089222704) (lf 62129856913457) (lf 62129856913457)) (lf 3506547)))) (node (node (node (node (lf 155659) (lf 810742499852582956) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 8486529193584326639668) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1022421580158320678) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 118761215098940) (lf 974947) (lf 974947))) (node (node (lf 5033385995) (lf 102263507845178) (lf 5033385995) (lf 5033385995)) (node (lf 16174686353) (lf 8855401027962940342330) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748119) (lf 1044959921408114758) (lf 119311441748119) (lf 119311441748119)) (lf 14093884496544902398014)) (node (node (lf 1237015) (lf 1080990363466727526) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 8855464093750886432854) (lf 1515577) (lf 1515577)) (node (lf 193520355475536) (lf 7010510426915794632724) (lf 193520355475536) (lf 193520355475536)) (lf 3227941)) (node (node (lf 104463940632718) (lf 9371756733043346669614) (lf 104463940632718) (lf 104463940632718)) (node (lf 13356277955) (lf 1022421578950361108) (lf 13356277955) (lf 13356277955)) (node (lf 1941675) (lf 7231952429390097743908) (lf 1941675) (lf 1941675)) (lf 3490133))) (node (node (node (lf 1597603) (lf 819750798618968110) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 918834384776822838) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 1022438073504071728) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1728691) (lf 8191291221909447508030) (lf 1728691) (lf 1728691))) (node (node (lf 13758734477) (lf 1144026463994478597) (lf 13758734477) (lf 13758734477)) (node (lf 12282388627) (lf 1144016568390189114) (lf 12282388627) (lf 12282388627)) (node (lf 14564376776) (lf 140753059471464) (lf 14564376776) (lf 14564376776)) (lf 3227907)) (node (node (lf 3825410069) (lf 8855220876281263800364) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665770) (lf 9371981942711529554020) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134705812644005) (lf 118757322391574) (lf 134705812644005) (lf 134705812644005)) (lf 3309873)) (node (node (lf 88255274378863047984037892) (lf 918829989548884014) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 1022424877619511318) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1974509) (lf 140751985213476) (lf 1974509) (lf 1974509)) (lf 3473761))) (node (node (node (lf 1237127) (lf 98965106835508) (lf 1237127) (lf 1237127)) (node (lf 26941189316623) (lf 9371909859828724056118) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901283135817486237712) (lf 107758783856700) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147447) (lf 140751985492038) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 139647037456462) (lf 3288604689) (lf 3288604689)) (node (lf 99517816152213) (lf 8486529206778466173004) (lf 99517816152213) (lf 99517816152213)) (node (lf 999920078253801626) (lf 7674728317161321299980) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244301)) (node (node (lf 1269899) (lf 918828887218683948) (lf 1269899) (lf 1269899)) (node (lf 69823216705583) (lf 1022413881831981068) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870067985174806694) (lf 140747823611930) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440955)) (node (node (lf 88858040197222780681601030) (lf 1144009971320422446) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 124805710135328) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 7231952435987167510576) (lf 7449927727) (lf 7449927727)) (lf 3457387))) (node (node (node (lf 1187973) (lf 1035927978779656246) (lf 1187973) (lf 1187973)) (node (lf 62125695672361) (lf 918836583800078394) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569923) (lf 1022425979815510078) (lf 14698569923) (lf 14698569923)) (lf 1693419988264583224)) (node (node (lf 3422740499) (lf 119854821228549) (lf 3422740499) (lf 3422740499)) (node (lf 34638307581975) (lf 1035947767908483150) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376054863) (lf 140747018305550) (lf 6376054863) (lf 6376054863)) (lf 3227927)) (node (node (lf 14832279693) (lf 9371927868729675431980) (lf 14832279693) (lf 14832279693)) (node (lf 140200551866543) (lf 1022413881966198798) (lf 140200551866543) (lf 140200551866543)) (node (lf 1049465172316979368) (lf 936857579513495584) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3211591)) (node (node (lf 3288670245) (lf 8043699249423435006004) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 1022418281489170468) (lf 15638143177) (lf 15638143177)) (node (lf 13577312605488510795824) (lf 1153043562209460272) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 918828890909671468) (lf 1138821) (lf 1138821)) (node (lf 3959775243) (lf 8855473082258443518004) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939109294114947084) (lf 124809066627110) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811059) (lf 120960775323708) (lf 811059) (lf 811059))) (node (node (lf 13624254603) (lf 112155421147143) (lf 13624254603) (lf 13624254603)) (node (lf 3959857203) (lf 8855419042361449857082) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 140751447810128) (lf 135804250415255) (lf 135804250415255)) (lf 141304358756543)) (node (node (lf 10256777044238889312262) (lf 131949449314309) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11511025036863824265240) (lf 9372026971011221946454) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 843875) (lf 8560117993903508357140) (lf 843875) (lf 843875)) (lf 3211559)) (node (node (lf 122058542596238) (lf 819750797746552878) (lf 122058542596238) (lf 122058542596238)) (node (lf 14161600707) (lf 124809066479636) (lf 14161600707) (lf 14161600707)) (node (lf 1859787) (lf 1153022670682914852) (lf 1859787) (lf 1859787)) (lf 3473751))) (node (node (node (lf 303109) (lf 918829990421299246) (lf 303109) (lf 303109)) (node (lf 90673421184014633310388236) (lf 8855355989767643299894) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 52232238784583) (lf 140752723509296) (lf 52232238784583) (lf 52232238784583)) (node (lf 991349) (lf 1153043563148984382) (lf 991349) (lf 991349))) (node (node (lf 9961593089371192508422) (lf 117656670355534) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1482805) (lf 1080976068271784012) (lf 1482805) (lf 1482805)) (node (lf 119311374549144) (lf 7674584201973245181964) (lf 119311374549144) (lf 119311374549144)) (lf 3449251)) (node (node (lf 14563877015) (lf 8412526040109193527340) (lf 14563877015) (lf 14563877015)) (node (lf 104466155454634) (lf 1080990362460094566) (lf 104466155454634) (lf 104466155454634)) (node (lf 9003074083391570215076) (lf 7674674279463350894614) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473717)) (node (node (lf 125905692598437) (lf 1144009971320078382) (lf 125905692598437) (lf 125905692598437)) (node (lf 47834058006599) (lf 1044959918186889238) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676941) (lf 1153018272770555942) (lf 15906676941) (lf 15906676941)) (lf 3391845))) (node (node (node (lf 139271) (lf 1035926879268028468) (lf 139271) (lf 139271)) (node (lf 91277957943850287122169870) (lf 981884782378696758) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131955422757008) (lf 114355853721660) (lf 131955422757008) (lf 131955422757008)) (node (lf 7986798679) (lf 990910679236706384) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456911) (lf 1035945570965700694) (lf 11879456911) (lf 11879456911)) (node (lf 1098979476296319140) (lf 8855473095452583051340) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 761947) (lf 140751985016844) (lf 761947) (lf 761947)) (lf 3211535)) (node (node (lf 14698111123) (lf 918828890037256236) (lf 14698111123) (lf 14698111123)) (node (lf 12819325103) (lf 1022421578413490188) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498697) (lf 140748494503968) (lf 57731273498697) (lf 57731273498697)) (lf 3195197)) (node (node (lf 127005875314855) (lf 8486322028001467220020) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416069) (lf 15234203680) (lf 5436416069) (lf 5436416069)) (node (lf 16175194343) (lf 118759067451440) (lf 16175194343) (lf 16175194343)) (lf 3408241))) (node (node (node (lf 1253521) (lf 1144014369970962486) (lf 1253521) (lf 1253521)) (node (lf 11216124826914795126800) (lf 8486421110491804434490) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5570600981) (lf 124809066823742) (lf 5570600981) (lf 5570600981)) (lf 1007707)) (node (node (lf 14161191059) (lf 1144034161046044762) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 1080989262411497550) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825364451415) (lf 999917874062278670) (lf 69825364451415) (lf 69825364451415)) (lf 3162395)) (node (node (lf 120956615032972) (lf 9371972904725949218860) (lf 120956615032972) (lf 120956615032972)) (node (lf 17114325175) (lf 1022425976594284558) (lf 17114325175) (lf 17114325175)) (node (lf 893003) (lf 140751447654432) (lf 893003) (lf 893003)) (lf 3375437)) (node (node (lf 7046832169) (lf 9371864822732938641460) (lf 7046832169) (lf 7046832169)) (node (lf 5167996939) (lf 1022424878559035428) (lf 5167996939) (lf 5167996939)) (node (lf 141303419314353) (lf 1044936275599523896) (lf 141303419314353) (lf 141303419314353)) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 1026915282100977708) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 9372026952319524274228) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 140752723427366) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007267) (lf 999920069864292412) (lf 2007267) (lf 2007267))) (node (node (lf 13624369291) (lf 1026932874152804428) (lf 13624369291) (lf 13624369291)) (node (lf 3691405331) (lf 8855464078357723643962) (lf 3691405331) (lf 3691405331)) (node (lf 135804653068439) (lf 122060287008862) (lf 135804653068439) (lf 135804653068439)) (lf 1153061708313116862)) (node (node (lf 14429642899) (lf 1144046255204073477) (lf 14429642899) (lf 14429642899)) (node (lf 12416639145) (lf 9371972930014716657754) (lf 12416639145) (lf 12416639145)) (node (lf 1892579) (lf 1044916484390223892) (lf 1892579) (lf 1892579)) (lf 3375405)) (node (node (lf 11208532131) (lf 7896044228741662457902) (lf 11208532131) (lf 11208532131)) (node (lf 5167980613) (lf 1022401787874983958) (lf 5167980613) (lf 5167980613)) (node (lf 1941613) (lf 990882084149493796) (lf 1941613) (lf 1941613)) (lf 3440987))) (node (node (node (lf 1351813) (lf 1080959577006932014) (lf 1351813) (lf 1351813)) (node (lf 1062946280693907620) (lf 981884780365332534) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644900102929465414) (lf 1022421581366280248) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958517) (lf 8560226106682844512324) (lf 958517) (lf 958517))) (node (node (lf 1187857) (lf 125353386082382) (lf 1187857) (lf 1187857)) (node (lf 33538930286629) (lf 8412679180088710447180) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232909840411) (lf 1153018271025725452) (lf 52232909840411) (lf 52232909840411)) (lf 3178761)) (node (node (lf 1269787) (lf 8043600165833586163756) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 124807724097604) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 108203214782563847118798886) (lf 1153025968278323222) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424567)) (node (node (lf 8412526037914533249156) (lf 9371927869829187059758) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118210990497987) (lf 1022418280818081818) (lf 118210990497987) (lf 118210990497987)) (node (lf 15906480301) (lf 7674701309857208188966) (lf 15906480301) (lf 15906480301)) (lf 3539301))) (node (node (node (lf 598033) (lf 98965107179572) (lf 598033) (lf 598033)) (node (lf 105015240155279) (lf 1026920778652483638) (lf 105015240155279) (lf 105015240155279)) (node (lf 712787) (lf 120952923586620) (lf 712787) (lf 712787)) (node (lf 17114783959) (lf 8191345275000580702288) (lf 17114783959) (lf 17114783959))) (node (node (lf 14027202705) (lf 1144031962022789206) (lf 14027202705) (lf 14027202705)) (node (lf 1098979476296204436) (lf 9372026965513663807564) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832853197) (lf 792711602964267022) (lf 14832853197) (lf 14832853197)) (lf 3178773)) (node (node (lf 12550627475) (lf 94566053691436) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 124809066414092) (lf 1564855) (lf 1564855)) (node (lf 66527500738633) (lf 140749299908640) (lf 66527500738633) (lf 66527500738633)) (lf 3309887)) (node (node (lf 8486322021408760414342) (lf 8043618184630142189620) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399367) (lf 124808529051680) (lf 14027399367) (lf 14027399367)) (node (lf 16040911023) (lf 1153030368069730352) (lf 16040911023) (lf 16040911023)) (lf 3359091))) (node (node (node (lf 1646745) (lf 963872583764852794) (lf 1646745) (lf 1646745)) (node (lf 132503030849709) (lf 981886979388588090) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531287651155066900) (lf 1022425980218163268) (lf 1531287651155066900) (lf 1531287651155066900)) (lf 140753864851676)) (node (node (lf 1220629) (lf 1080989263820882020) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 1144040757645852750) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967070935) (lf 1153049057485979662) (lf 14967070935) (lf 14967070935)) (lf 3178785)) (node (node (lf 14966546583) (lf 1080958476622889004) (lf 14966546583) (lf 14966546583)) (node (lf 17248493745) (lf 1022399588717477908) (lf 17248493745) (lf 17248493745)) (node (lf 909355) (lf 17181638688) (lf 909355) (lf 909355)) (lf 3440975)) (node (node (lf 12416524455) (lf 1144013269854961716) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 1022438072698765348) (lf 13758980291) (lf 13758980291)) (node (lf 9445818464107210014896) (lf 8117504242315940200504) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3359103))))) (node (node (node (node (node (lf 155655) (lf 3506559) (lf 155655) (lf 155655)) (node (lf 12416589993) (lf 8855419039062914973748) (lf 12416589993) (lf 12416589993)) (node (lf 981896882577490058) (lf 1022418281623388198) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974965) (lf 1044942872669356092) (lf 974965) (lf 974965))) (node (node (lf 2885787659) (lf 1080966174076698682) (lf 2885787659) (lf 2885787659)) (node (lf 11879686289) (lf 8043744288718243676218) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248672326) (lf 1044959921273897028) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2089087)) (node (node (lf 12147925139) (lf 1144039658738401380) (lf 12147925139) (lf 12147925139)) (node (lf 9076626847213796245654) (lf 8855419057754612645974) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376103969) (lf 972867689397911572) (lf 6376103969) (lf 6376103969)) (lf 3391779)) (node (node (lf 14966513807) (lf 8043591159733843034158) (lf 14966513807) (lf 14966513807)) (node (lf 17181376688) (lf 1022418280415428628) (lf 17181376688) (lf 17181376688)) (node (lf 1958125) (lf 8560081973902582349860) (lf 1958125) (lf 1958125)) (lf 3391829))) (node (node (node (lf 1335435) (lf 1144008872278605868) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 8855274924974350483510) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 1022431476434206768) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 972886383914434622) (lf 2023603) (lf 2023603))) (node (node (lf 9887797121270329483268) (lf 1080976069815566412) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12148170899) (lf 9371981919621785370682) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 17181638779) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2105585)) (node (node (lf 2214797335) (lf 139647037456504) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 9372026973210245202010) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280644) (lf 140751985082388) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457327)) (node (node (lf 1351717) (lf 837765196256067630) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 1022418280549646358) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315693613) (lf 8560172045895129923620) (lf 7315693613) (lf 7315693613)) (lf 3375457))) (node (node (node (lf 319495) (lf 819754097288069172) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 8043744286519220420662) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 140749837197368) (lf 7583965261) (lf 7583965261)) (node (lf 8523817079) (lf 1153049061109858372) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731789) (lf 9060679758) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025196665124454420) (lf 8855419052257054507084) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 104576584825607806998102042) (lf 1044912086343712780) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326217)) (node (node (lf 1270064576834265106) (lf 8412553061706957799468) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1564735) (lf 124803965255692) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394278) (lf 140751985098774) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309881)) (node (node (lf 30239724199971) (lf 8855473078959908634670) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035937878814244998) (lf 124809066528794) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584210991) (lf 1153035864956862502) (lf 7584210991) (lf 7584210991)) (lf 3359083))) (node (node (node (lf 1253511) (lf 100064618463286) (lf 1253511) (lf 1253511)) (node (lf 8781505959233624260750) (lf 1080963974181027894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698602707) (lf 17180680252) (lf 14698602707) (lf 14698602707)) (node (lf 66528440295481) (lf 1044956074325377116) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3422724115) (lf 1080983766262743130) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930775) (lf 117655797940302) (lf 34638441930775) (lf 34638441930775)) (node (lf 6376087639) (lf 7674638246268285353998) (lf 6376087639) (lf 6376087639)) (lf 3326229)) (node (node (lf 10403094669) (lf 8412697176895033917484) (lf 10403094669) (lf 10403094669)) (node (lf 105015911309487) (lf 124804099473422) (lf 105015911309487) (lf 105015911309487)) (node (lf 1080992019110461640) (lf 17180360736) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3293509)) (node (node (lf 3288670247) (lf 9371783757939645825076) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 17181728800) (lf 15638012101) (lf 15638012101)) (node (lf 62129454063665) (lf 999917876343980080) (lf 62129454063665) (lf 62129454063665)) (lf 3539315)))) (node (node (node (node (lf 286731) (lf 810742494416699399) (lf 286731) (lf 286731)) (node (lf 3154485291) (lf 8855464075059188760628) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 1022424878693253158) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974931) (lf 990906273405468732) (lf 974931) (lf 974931))) (node (node (lf 9597722763) (lf 102263642062906) (lf 9597722763) (lf 9597722763)) (node (lf 8855234388183685070992) (lf 9371909862027747311674) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122610110881991) (lf 118761215254608) (lf 122610110881991) (lf 122610110881991)) (lf 14093884496544365527102)) (node (node (lf 10256632912558071889926) (lf 126452763656294) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 66524279136309) (lf 9371972927815693402198) (lf 66524279136309) (lf 66524279136309)) (node (lf 193520355475488) (lf 1153018271562596372) (lf 193520355475488) (lf 193520355475488)) (lf 3260709)) (node (node (lf 122056126677134) (lf 8043600166933097791534) (lf 122056126677134) (lf 122056126677134)) (node (lf 13624713411) (lf 1022424877485293588) (lf 13624713411) (lf 13624713411)) (node (lf 1958115) (lf 7674674287159932289060) (lf 1958115) (lf 1958115)) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 819750798753185838) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350157) (lf 7896125297933001785398) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898132620) (lf 1022439173015715888) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1108019663920054450) (lf 1153035866567475262) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7527046280383705464964) (lf 1144026464464650316) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 963882476215320652) (lf 12550824099) (lf 12550824099)) (node (lf 119311374549144) (lf 1153002877862707212) (lf 119311374549144) (lf 119311374549144)) (lf 3260675)) (node (node (lf 3825475609) (lf 9371729710346070769708) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550600218) (lf 1080989262948466788) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003074085041039229124) (lf 1153011674626949142) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375413)) (node (node (lf 88255274414891845003001860) (lf 9371864819434403758126) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026932878448541828) (lf 1022425977131155478) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175177933) (lf 1153049058962374692) (lf 16175177933) (lf 16175177933)) (lf 3490145))) (node (node (node (lf 1368199) (lf 963869285229969460) (lf 1368199) (lf 1368199)) (node (lf 34637904994319) (lf 8412697182392592056374) (lf 34637904994319) (lf 34637904994319)) (node (lf 131955422757064) (lf 124807723647036) (lf 131955422757064) (lf 131955422757064)) (node (lf 8523800679) (lf 8560289158177139441734) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436088337) (lf 981902375437156438) (lf 5436088337) (lf 5436088337)) (node (lf 101716973625493) (lf 8855464088253328293964) (lf 101716973625493) (lf 101716973625493)) (node (lf 990912328639266970) (lf 8560172032700990390284) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260685)) (node (node (lf 1532059) (lf 7896125292435443646508) (lf 1532059) (lf 1532059)) (node (lf 69823216672815) (lf 1022418279878557708) (lf 69823216672815) (lf 69823216672815)) (node (lf 1908841) (lf 8560226083593100328986) (lf 1908841) (lf 1908841)) (lf 3473723)) (node (node (lf 88859811084653856798556166) (lf 7527091336166825705524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 124806381305888) (lf 4899528773) (lf 4899528773)) (node (lf 8523735119) (lf 8560118009296671146032) (lf 8523735119) (lf 8523735119)) (lf 3506539))) (node (node (node (lf 1253509) (lf 1080963975053443126) (lf 1253509) (lf 1253509)) (node (lf 62125695672337) (lf 7896125300132025040954) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 936853182742134846) (lf 14698569875) (lf 14698569875)) (lf 1693419988264484920)) (node (node (lf 10134659219) (lf 119855693889626) (lf 10134659219) (lf 10134659219)) (node (lf 65425170161703) (lf 1080983764853276750) (lf 65425170161703) (lf 65425170161703)) (node (lf 8523604055) (lf 1153030365788028942) (lf 8523604055) (lf 8523604055)) (lf 3277079)) (node (node (lf 10335977612) (lf 8486529189186280128556) (lf 10335977612) (lf 10335977612)) (node (lf 17114325179) (lf 1022418280012775438) (lf 17114325179) (lf 17114325179)) (node (lf 1080992019110232232) (lf 140750776483872) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3260743)) (node (node (lf 3825541157) (lf 8412634130898297126964) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 90166597746724) (lf 1663051) (lf 1663051)) (node (lf 13577312604388730732592) (lf 882806686598266936) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 963864887183458348) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 1035926878395613236) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 1022438072832983078) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 679987) (lf 122060286967868) (lf 679987) (lf 679987))) (node (node (lf 10403045515) (lf 112159246368844) (lf 10403045515) (lf 10403045515)) (node (lf 3557187619) (lf 981886981401952314) (lf 3557187619) (lf 3557187619)) (node (lf 122609976631447) (lf 140752723771472) (lf 122609976631447) (lf 122609976631447)) (lf 1153061708850118878)) (node (node (lf 12282175639) (lf 131950321795184) (lf 12282175639) (lf 12282175639)) (node (lf 11511308765289750265880) (lf 8486529214475047567450) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 811075) (lf 1153022669609173012) (lf 811075) (lf 811075)) (lf 3227943)) (node (node (lf 158331889188880) (lf 9371765740242601426990) (lf 158331889188880) (lf 158331889188880)) (node (lf 8338874188302428700867) (lf 1022439171136667668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859755) (lf 882795691481989156) (lf 1859755) (lf 1859755)) (lf 3490135))) (node (node (node (lf 565253) (lf 95666571952174) (lf 565253) (lf 565253)) (node (lf 90673421238057828838834188) (lf 918834387595395126) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523106831) (lf 140749300523056) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121131061) (lf 1153049060707205182) (lf 8121131061) (lf 8121131061))) (node (node (lf 9961593105863934074886) (lf 117656804573262) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 33538930286643) (lf 112158239735884) (lf 33538930286643) (lf 33538930286643)) (node (lf 14564262040) (lf 1153011673955860492) (lf 14564262040) (lf 14564262040)) (lf 3482023)) (node (node (lf 12416393365) (lf 810742498980167724) (lf 12416393365) (lf 12416393365)) (node (lf 104466155454618) (lf 9372026979807314968678) (lf 104466155454618) (lf 104466155454618)) (node (lf 65427989127207) (lf 990874387568099350) (lf 65427989127207) (lf 65427989127207)) (lf 3522869)) (node (node (lf 125906229502117) (lf 8412697177994545545262) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 124804904779802) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676909) (lf 7674674288259443916838) (lf 15906676909) (lf 15906676909)) (lf 3424613))) (node (node (node (lf 204807) (lf 1080962875541815348) (lf 204807) (lf 204807)) (node (lf 97318524510351) (lf 9371927874227233570870) (lf 97318524510351) (lf 97318524510351)) (node (lf 131955422724240) (lf 124808529051708) (lf 131955422724240) (lf 131955422724240)) (node (lf 7986798647) (lf 999917878491463760) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940559) (lf 1080981567239487574) (lf 14026940559) (lf 14026940559)) (node (lf 1098979476296319124) (lf 1035940072535146572) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6241869901) (lf 1153049057351761932) (lf 6241869901) (lf 6241869901)) (lf 3244303)) (node (node (lf 12550627467) (lf 9371864818334892130348) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 1022424876948422668) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 936839987327189024) (lf 66528037642343) (lf 66528037642343)) (lf 3244349)) (node (node (lf 127005875364007) (lf 819754096281436212) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047028805) (lf 124807320944672) (lf 7047028805) (lf 7047028805)) (node (lf 17114734831) (lf 1044931877553012784) (lf 17114734831) (lf 17114734831)) (lf 3441009))) (node (node (node (lf 1384593) (lf 918836587491065914) (lf 1384593) (lf 1384593)) (node (lf 11216124826914795094032) (lf 8855355991966666555450) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6241689621) (lf 1022438074443595838) (lf 6241689621) (lf 6241689621)) (lf 1007675)) (node (node (lf 10403111059) (lf 1144034161180262490) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 125352379449422) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451407) (lf 140751985033230) (lf 69825364451407) (lf 69825364451407)) (lf 3195163)) (node (node (lf 14765162636) (lf 8855473077860397006892) (lf 14765162636) (lf 14765162636)) (node (lf 12819308721) (lf 1022431474152505358) (lf 12819308721) (lf 12819308721)) (node (lf 909411) (lf 120960775323680) (lf 909411) (lf 909411)) (lf 3440973)) (node (node (lf 7046897705) (lf 981883680853704756) (lf 7046897705) (lf 7046897705)) (node (lf 6107553867) (lf 1022425978070679588) (lf 6107553867) (lf 6107553867)) (node (lf 132506789224625) (lf 140749836877880) (lf 132506789224625) (lf 132506789224625)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 1080958477495304236) (lf 1204359) (lf 1204359)) (node (lf 12550791339) (lf 1144013269855305780) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301381) (lf 1022418282294476848) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007251) (lf 140752253059132) (lf 2007251) (lf 2007251))) (node (node (lf 7453250302387237781643) (lf 1026932874287022156) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959840787) (lf 1026922977675739194) (lf 3959840787) (lf 3959840787)) (node (lf 135804116066455) (lf 124809469689950) (lf 135804116066455) (lf 135804116066455)) (lf 1148553160883421374)) (node (node (lf 14429905047) (lf 1144046255673950320) (lf 14429905047) (lf 14429905047)) (node (lf 12416639129) (lf 8855473103149164445786) (lf 12416639129) (lf 12416639129)) (node (lf 1859779) (lf 140747420958740) (lf 1859779) (lf 1859779)) (lf 3440941)) (node (node (lf 11476967587) (lf 8043618181331607306286) (lf 11476967587) (lf 11476967587)) (node (lf 6778593349) (lf 124804636344342) (lf 6778593349) (lf 6778593349)) (node (lf 7584194661) (lf 140748494700580) (lf 7584194661) (lf 7584194661)) (lf 3473755))) (node (node (node (lf 1613957) (lf 95666438078510) (lf 1613957) (lf 1613957)) (node (lf 8707655931444491223180) (lf 1026920777310126134) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 1022424879901212728) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 1153035866970128452) (lf 2007269) (lf 2007269))) (node (node (lf 1140973581) (lf 126452897726542) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286613) (lf 8855401037858544992332) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961290) (lf 7231952416195958210572) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211529)) (node (node (lf 50031738707987) (lf 8412535047308448284716) (lf 50031738707987) (lf 50031738707987)) (node (lf 33539064504365) (lf 1022395190134030348) (lf 33539064504365) (lf 33539064504365)) (node (lf 108203214782563297027211302) (lf 972886381230080022) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473719)) (node (node (lf 8412526040113556504708) (lf 8486529190285791756334) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520195) (lf 84669039607834) (lf 127007083520195) (lf 127007083520195)) (node (lf 1957999) (lf 1153025969352065062) (lf 1957999) (lf 1957999)) (lf 3359079))) (node (node (node (lf 335897) (lf 1144013270325116980) (lf 335897) (lf 335897)) (node (lf 131403519221903) (lf 9371972910223507357750) (lf 131403519221903) (lf 131403519221903)) (node (lf 745555) (lf 122052435230780) (lf 745555) (lf 745555)) (node (lf 17114783927) (lf 8560289163674697580624) (lf 17114783927) (lf 17114783927))) (node (node (lf 936845489248256140) (lf 1144031962157006934) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1499191) (lf 1144026463994839116) (lf 1499191) (lf 1499191)) (node (lf 14832853197) (lf 936826793187606542) (lf 14832853197) (lf 14832853197)) (lf 3195157)) (node (node (lf 14698111123) (lf 1144008871808450604) (lf 14698111123) (lf 14698111123)) (node (lf 17114325175) (lf 1022439170599796748) (lf 17114325175) (lf 17114325175)) (node (lf 108807751456828358694338600) (lf 936849882931986464) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3350935)) (node (node (lf 8486322024707362447494) (lf 8412553066105004310580) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14564270279) (lf 14496325664) (lf 14564270279) (lf 14564270279)) (node (lf 17114718383) (lf 972891880533131312) (lf 17114718383) (lf 17114718383)) (lf 3391859))) (node (node (node (lf 1646761) (lf 981886982274367546) (lf 1646761) (lf 1646761)) (node (lf 11879702697) (lf 1035930175722340410) (lf 11879702697) (lf 11879702697)) (node (lf 12544308438262308438036) (lf 1022431477776384068) (lf 12544308438262308438036) (lf 12544308438262308438036)) (lf 17181868268)) (node (node (lf 3556941843) (lf 1080989263955099748) (lf 3556941843) (lf 3556941843)) (node (lf 135801968320663) (lf 131949449314382) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587355) (lf 972859992816402452) (lf 17114587355) (lf 17114587355)) (lf 3211553)) (node (node (lf 12819062927) (lf 9372026947921477763116) (lf 12819062927) (lf 12819062927)) (node (lf 12752191664) (lf 124804502126612) (lf 12752191664) (lf 12752191664)) (node (lf 811083) (lf 8560036937906308562980) (lf 811083) (lf 811083)) (lf 3457359)) (node (node (lf 15637749927) (lf 8412679166894570913844) (lf 15637749927) (lf 15637749927)) (node (lf 14698520779) (lf 1022439172210409508) (lf 14698520779) (lf 14698520779)) (node (lf 8892402629997261095088) (lf 1153035866164822072) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3383707))))) (node (node (node (node (node (lf 286727) (lf 3539327) (lf 286727) (lf 286727)) (node (lf 15637815465) (lf 981883682867068980) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 91266109374502) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 140750642249788) (lf 958563) (lf 958563))) (node (node (lf 1812062219) (lf 1080966172666970119) (lf 1812062219) (lf 1812062219)) (node (lf 16174686381) (lf 8412679170193105797178) (lf 16174686381) (lf 16174686381)) (node (lf 12618104422856248672278) (lf 140752723673156) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 14093884496544902529118)) (node (node (lf 12147957909) (lf 1080990363332509798) (lf 12147957909) (lf 12147957909)) (node (lf 9076653869361651826838) (lf 981902374564741206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376005665) (lf 8560027921910960783380) (lf 6376005665) (lf 6376005665)) (lf 3178789)) (node (node (lf 14966841495) (lf 8412526041208705155118) (lf 14966841495) (lf 14966841495)) (node (lf 1597507) (lf 81370504724500) (lf 1597507) (lf 1597507)) (node (lf 1941731) (lf 1153018272636338212) (lf 1941731) (lf 1941731)) (lf 3424597))) (node (node (node (lf 1597579) (lf 1144008872412823596) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 837769594302578742) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 118759067770928) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859795) (lf 1153030369009254462) (lf 1859795) (lf 1859795))) (node (node (lf 11610988683) (lf 112159112495180) (lf 11610988683) (lf 11610988683)) (node (lf 12550856883) (lf 1080966173204283450) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061472918) (lf 1044959923018727518) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162371)) (node (node (lf 3825410071) (lf 8043564137036567134252) (lf 3825410071) (lf 3825410071)) (node (lf 34638710399027) (lf 1144034160576233562) (lf 34638710399027) (lf 34638710399027)) (node (lf 107598678076773038304280612) (lf 1153049057888632852) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211569)) (node (node (lf 55528894341157) (lf 9371783754641110941742) (lf 55528894341157) (lf 55528894341157)) (node (lf 918844288368394372) (lf 82470016352278) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315497005) (lf 1153029267752779812) (lf 7315497005) (lf 7315497005)) (lf 3408225))) (node (node (node (lf 581639) (lf 837768495663366196) (lf 581639) (lf 581639)) (node (lf 34637904994347) (lf 8412679167994082541622) (lf 34637904994347) (lf 34637904994347)) (node (lf 62127843418129) (lf 140752723574840) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147495) (lf 1153035867104346182) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 139646903238734) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740197) (lf 981896877006602316) (lf 101716973740197) (lf 101716973740197)) (node (lf 999920078253867210) (lf 140746884087820) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178765)) (node (node (lf 1270064576834265098) (lf 837764096744439852) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 34638576148527) (lf 1022407284762116108) (lf 34638576148527) (lf 34638576148527)) (node (lf 8781695141208057757862) (lf 936833390257373210) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359035)) (node (node (lf 56628540137507) (lf 1035923579860729902) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486466154191170060422) (lf 1044959918455324698) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735143) (lf 1153049059096592422) (lf 8523735143) (lf 8523735143)) (lf 3391851))) (node (node (node (lf 1384583) (lf 963870384741597238) (lf 1384583) (lf 1384583)) (node (lf 1450033) (lf 9372026953419035902006) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 17181728828) (lf 14430134467) (lf 14430134467)) (node (lf 1693419988264583272) (lf 140752254074972) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5570207763) (lf 1080983764853276679) (lf 5570207763) (lf 5570207763)) (node (lf 65425170178103) (lf 1144031961552699470) (lf 65425170178103) (lf 65425170178103)) (node (lf 6376087631) (lf 1153018271159943182) (lf 6376087631) (lf 6376087631)) (lf 3162391)) (node (node (lf 14832328853) (lf 8855419034664868462636) (lf 14832328853) (lf 14832328853)) (node (lf 12819325111) (lf 1022407284896333838) (lf 12819325111) (lf 12819325111)) (node (lf 1080992019110461608) (lf 140750239547424) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3342661)) (node (node (lf 3825541159) (lf 918833285265195060) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 1022408385884373028) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488510992464) (lf 140751985311792) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 819749699107340332) (lf 286739) (lf 286739)) (node (lf 3959791659) (lf 1026919679140855860) (lf 3959791659) (lf 3959791659)) (node (lf 100344237589254090412032012) (lf 1022425978204897318) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 974899) (lf 1044949469739221052) (lf 974899) (lf 974899))) (node (node (lf 10403029131) (lf 1144016568860000314) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 8412697184591615311930) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 124809066971216) (lf 122610110881943) (lf 122610110881943)) (lf 115457101795695841518534718)) (node (node (lf 10256777027746147745798) (lf 126452897874022) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 66524279136297) (lf 8855473100950141190230) (lf 66524279136297) (lf 66524279136297)) (node (lf 1859683) (lf 7231952420594004721684) (lf 1859683) (lf 1859683)) (lf 3309861)) (node (node (lf 122058542629014) (lf 8412535048407959912494) (lf 122058542629014) (lf 122058542629014)) (node (lf 14161584323) (lf 1022425976996937748) (lf 14161584323) (lf 14161584323)) (node (lf 1958091) (lf 972878685588095012) (lf 1958091) (lf 1958091)) (lf 3408215))) (node (node (node (lf 106501) (lf 837765197128482862) (lf 106501) (lf 106501)) (node (lf 33538124849165) (lf 8043699250522946633782) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854107422429315212) (lf 1044959919931719728) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 999917877283504190) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 1144026463994478599) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 981896874993238092) (lf 12550824083) (lf 12550824083)) (node (lf 14564376728) (lf 118756651302924) (lf 14564376728) (lf 14564376728)) (lf 3293443)) (node (node (lf 10268893333) (lf 7527082324569524437036) (lf 10268893333) (lf 10268893333)) (node (lf 94905178115550791936065562) (lf 9372026978707803340900) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9003074085041039229092) (lf 7674593214670058078230) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391797)) (node (node (lf 99517413499043) (lf 981880382318821422) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026932878649892996) (lf 1022431474689376278) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16175177901) (lf 6789194543922755797030) (lf 16175177901) (lf 16175177901)) (lf 3514795))) (node (node (node (lf 1630343) (lf 981883683739484212) (lf 1630343) (lf 1630343)) (node (lf 34637770711055) (lf 8486484158687564480566) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912656949392) (lf 108858295500860) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523800663) (lf 1153043563685855302) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436219409) (lf 981902375571374166) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025301) (lf 1026932873280389196) (lf 134702591025301) (lf 134702591025301)) (node (lf 999919527894007962) (lf 990910674673303564) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293453)) (node (node (lf 1794203) (lf 8043699245025388494892) (lf 1794203) (lf 1794203)) (node (lf 1432179320012849198) (lf 76972458213388) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 62129454243941) (lf 140751985131546) (lf 62129454243941) (lf 62129454243941)) (lf 3506491)) (node (node (lf 88859811120682653817520134) (lf 8043600170231632674868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 124806918242336) (lf 5436416071) (lf 5436416071)) (node (lf 8523735087) (lf 1153022671488221232) (lf 8523735087) (lf 8523735087)) (lf 3285391))) (node (node (node (lf 1384581) (lf 100064484589622) (lf 1384581) (lf 1384581)) (node (lf 11215841098488869093392) (lf 8043699252721969889338) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 981902380672499858) (lf 1022431477373730878) (lf 981902380672499858) (lf 981902380672499858)) (lf 1693419988130267192)) (node (node (lf 10403094675) (lf 119854821228551) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 119854821228622) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523604047) (lf 8117504219226196017166) (lf 8523604047) (lf 8523604047)) (lf 3293463)) (node (node (lf 14765211796) (lf 8855464070661142249516) (lf 14765211796) (lf 14765211796)) (node (lf 12819292335) (lf 78071969841166) (lf 12819292335) (lf 12819292335)) (node (lf 1080992018976014504) (lf 118761215098912) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3293511)) (node (node (lf 7046766629) (lf 8855355988668131672116) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 124805576097828) (lf 5302231115) (lf 5302231115)) (node (lf 132507192074449) (lf 936849882932019256) (lf 132507192074449) (lf 132507192074449)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 981879285692973100) (lf 1335429) (lf 1335429)) (node (lf 11611234467) (lf 9371981916323250487348) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114897932) (lf 1022439172344627238) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 111830139851395718072385586) (lf 127557845188668) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476787339) (lf 963882479369502796) (lf 11476787339) (lf 11476787339)) (node (lf 3959873587) (lf 9371927876426256826426) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 120960775381084) (lf 118211661586583) (lf 118211661586583)) (lf 1153061708850118846)) (node (node (lf 14429659287) (lf 131949449314311) (lf 14429659287) (lf 14429659287)) (node (lf 11511308765289616048152) (lf 8855464095949909688410) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 811043) (lf 936830091722719252) (lf 811043) (lf 811043)) (lf 3260711)) (node (node (lf 2617548835) (lf 7527109347266800336942) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 1044959918052671508) (lf 1613893) (lf 1613893)) (node (lf 1663147) (lf 936838887815741476) (lf 1663147) (lf 1663147)) (lf 3359067))) (node (node (node (lf 1155205) (lf 981880385338818606) (lf 1155205) (lf 1155205)) (node (lf 97318390243469) (lf 9371864823832450269238) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784527) (lf 101161714024504) (lf 52232238784527) (lf 52232238784527)) (node (lf 958565) (lf 972891881875308612) (lf 958565) (lf 958565))) (node (node (lf 11745222795) (lf 119855693643854) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579221) (lf 1144026463994495052) (lf 31339638579221) (lf 31339638579221)) (node (lf 1794139) (lf 6789194529629104635916) (lf 1794139) (lf 1794139)) (lf 3514795)) (node (node (lf 14563877013) (lf 9371756731943835041836) (lf 14563877013) (lf 14563877013)) (node (lf 104466155389082) (lf 1144040757646000230) (lf 104466155389082) (lf 104466155389082)) (node (lf 57731273252903) (lf 140747555176470) (lf 57731273252903) (lf 57731273252903)) (lf 3359031)) (node (node (lf 6641602578041397330052) (lf 8855419035764380090414) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98530627489893313900199942) (lf 1022407285701640218) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941709) (lf 8560118003799113007142) (lf 1941709) (lf 1941709)) (lf 3457381))) (node (node (node (lf 204817) (lf 1080962875676033076) (lf 204817) (lf 204817)) (node (lf 105015240155303) (lf 8486529194683838267446) (lf 105015240155303) (lf 105015240155303)) (node (lf 1080978823225868432) (lf 14496325692) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7986667575) (lf 1044953874765250640) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456909) (lf 117656670634070) (lf 11879456909) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 9371981929517390020684) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241869901) (lf 6124985643284297842702) (lf 6241869901) (lf 6241869901)) (lf 3260687)) (node (node (lf 14698111115) (lf 981879282807193644) (lf 14698111115) (lf 14698111115)) (node (lf 17114325179) (lf 1022425976460066828) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642341) (lf 936845484885409824) (lf 66528037642341) (lf 66528037642341)) (lf 3277117)) (node (node (lf 6715398561535624495238) (lf 9371765743541136310324) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047094345) (lf 124807723647008) (lf 7047094345) (lf 7047094345)) (node (lf 16175194287) (lf 140749300006960) (lf 16175194287) (lf 16175194287)) (lf 3457393))) (node (node (node (lf 1646737) (lf 102263507501114) (lf 1646737) (lf 1646737)) (node (lf 11216124826914660876304) (lf 918836586618650682) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1531287651155066948) (lf 1044959920871243838) (lf 1531287651155066948) (lf 1531287651155066948)) (lf 17248985309)) (node (node (lf 14161207443) (lf 1035953267547095140) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 1144039658134208590) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364418639) (lf 8560289127390813863950) (lf 69825364418639) (lf 69825364418639)) (lf 3244315)) (node (node (lf 10403111055) (lf 1035922480349102124) (lf 10403111055) (lf 10403111055)) (node (lf 17248542905) (lf 124809066430478) (lf 17248542905) (lf 17248542905)) (node (lf 1007727) (lf 122060286967840) (lf 1007727) (lf 1007727)) (lf 3457357)) (node (node (lf 11342766245) (lf 1080962874132250676) (lf 11342766245) (lf 11342766245)) (node (lf 6107521091) (lf 1022431475628900388) (lf 6107521091) (lf 6107521091)) (node (lf 141303419117745) (lf 7674701319752812838968) (lf 141303419117745) (lf 141303419117745)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 1080958477629521964) (lf 1335431) (lf 1335431)) (node (lf 11745452171) (lf 7527109351664846848054) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 96763667513392) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007219) (lf 140752387293244) (lf 2007219) (lf 2007219))) (node (node (lf 1155085) (lf 1035940073407561804) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 9371972912422530613306) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571270) (lf 127558584303720) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17249067249)) (node (node (lf 7896026202252887867526) (lf 1144046255204073479) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416622761) (lf 1035947769116541018) (lf 12416622761) (lf 12416622761)) (node (lf 1859747) (lf 1153029266679037972) (lf 1859747) (lf 1859747)) (lf 3457325)) (node (node (lf 12013838499) (lf 8412553062806469427246) (lf 12013838499) (lf 12013838499)) (node (lf 6778626117) (lf 1022407285433204758) (lf 6778626117) (lf 6778626117)) (node (lf 7584194637) (lf 8117423166527531106340) (lf 7584194637) (lf 7584194637)) (lf 3490139))) (node (node (node (lf 1105927) (lf 1144009971790233646) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907596) (lf 1080963973643878454) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465229) (lf 1022431476971077688) (lf 5436465229) (lf 5436465229)) (node (lf 2007221) (lf 999917877686157380) (lf 2007221) (lf 2007221))) (node (node (lf 2214731791) (lf 131950321729614) (lf 2214731791) (lf 2214731791)) (node (lf 31339638464533) (lf 963882478497087564) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357961242) (lf 882782497342455820) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227913)) (node (node (lf 50031738707979) (lf 9371765739143089799212) (lf 50031738707979) (lf 50031738707979)) (node (lf 173726931304500) (lf 1022398488668962828) (lf 173726931304500) (lf 173726931304500)) (node (lf 128108608413863) (lf 1153030366324899862) (lf 128108608413863) (lf 128108608413863)) (lf 3211577)) (node (node (lf 8412526040113757855876) (lf 8855464071760653877294) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023060679) (lf 124804905009178) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211047) (lf 972886382303821862) (lf 7584211047) (lf 7584211047)) (lf 3408231))) (node (node (node (lf 598057) (lf 1144013270459334708) (lf 598057) (lf 598057)) (node (lf 8781505959783715651750) (lf 8855473083357955145782) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 680003) (lf 124809468690492) (lf 680003) (lf 680003)) (node (lf 16577781975) (lf 1153043564356943952) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 1026940570734198874) (lf 1204243) (lf 1204243)) (node (lf 34638441930803) (lf 981902372551442510) (lf 34638441930803) (lf 34638441930803)) (node (lf 1810651) (lf 140747018076174) (lf 1810651) (lf 1810651)) (lf 3227925)) (node (node (lf 14698111115) (lf 8043744281021662281772) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 1044959917515800588) (lf 1564847) (lf 1564847)) (node (lf 132506789404901) (lf 114354578489376) (lf 132506789404901) (lf 132506789404901)) (lf 3547567)) (node (node (lf 8486322024707295297670) (lf 8486340042399976734772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012103) (lf 15235481632) (lf 15638012103) (lf 15638012103)) (node (lf 1974385) (lf 8117504237917893689392) (lf 1974385) (lf 1974385)) (lf 3424627))) (node (node (node (lf 7379454317793767374980) (lf 1026922978548154426) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16174686383) (lf 1080966172667134010) (lf 16174686383) (lf 16174686383)) (node (lf 1531287651154952212) (lf 124809066872900) (lf 1531287651154952212) (lf 1531287651154952212)) (lf 17181868252)) (node (node (lf 3556974613) (lf 125353252028516) (lf 3556974613) (lf 3556974613)) (node (lf 7010591510958326464662) (lf 1144046255204073550) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114587351) (lf 118757188173844) (lf 17114587351) (lf 17114587351)) (lf 3244321)) (node (node (lf 14966546575) (lf 1144008871808794668) (lf 14966546575) (lf 14966546575)) (node (lf 17181425848) (lf 1022407285298987028) (lf 17181425848) (lf 17181425848)) (node (lf 811051) (lf 1153012775078117412) (lf 811051) (lf 811051)) (lf 3211601)) (node (node (lf 11879653541) (lf 8855401024664405458996) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 1044959919126413348) (lf 13758980235) (lf 13758980235)) (node (lf 9445818464107209818288) (lf 882809985133166652) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3408255))))) (node (node (node (node (node (lf 548871) (lf 783720902088310828) (lf 548871) (lf 548871)) (node (lf 15637881001) (lf 9371927873127721943092) (lf 15637881001) (lf 15637881001)) (node (lf 51132727140421) (lf 124805710315558) (lf 51132727140421) (lf 51132727140421)) (node (lf 958547) (lf 140750776483900) (lf 958547) (lf 958547))) (node (node (lf 2885804043) (lf 1080966174210916410) (lf 2885804043) (lf 2885804043)) (node (lf 16174686377) (lf 8486466146488078221370) (lf 16174686377) (lf 16174686377)) (node (lf 12618104419007622332438) (lf 124809066889286) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 14093884496544902529086)) (node (node (lf 810731505810817156) (lf 1080990361923141639) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653868811560468630) (lf 9371927891819419615318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241787937) (lf 1153011674492731412) (lf 6241787937) (lf 6241787937)) (lf 3195173)) (node (node (lf 14966841487) (lf 810743598491795502) (lf 14966841487) (lf 14966841487)) (node (lf 4765294659) (lf 124804502355988) (lf 4765294659) (lf 4765294659)) (node (lf 1941707) (lf 828752495416639524) (lf 1941707) (lf 1941707)) (lf 3473749))) (node (node (node (lf 1335443) (lf 810743599364210734) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 9371783759039157452854) (lf 33538393350181) (lf 33538393350181)) (node (lf 8117504253868195217548) (lf 124809066709040) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859763) (lf 972891881472655422) (lf 1859763) (lf 1859763))) (node (node (lf 11611021453) (lf 112159246712908) (lf 11611021453) (lf 11611021453)) (node (lf 12282388643) (lf 9372026955618059157562) (lf 12282388643) (lf 12282388643)) (node (lf 9076798001593970114710) (lf 140752723886174) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195139)) (node (node (lf 2214797333) (lf 8412499018511429255212) (lf 2214797333) (lf 2214797333)) (node (lf 34638710399003) (lf 8855473108646722584676) (lf 34638710399003) (lf 34638710399003)) (node (lf 107598678076771388835266596) (lf 936831191234117654) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260721)) (node (node (lf 88253503491431971867082756) (lf 7896125293534955274286) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412634141899923931268) (lf 124804636573718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175177957) (lf 1153035864822644772) (lf 16175177957) (lf 16175177957)) (lf 3440993))) (node (node (node (lf 1171591) (lf 918833288956182580) (lf 1171591) (lf 1171591)) (node (lf 34637904994343) (lf 8486466144289054965814) (lf 34637904994343) (lf 34637904994343)) (node (lf 7583965201) (lf 124807320944700) (lf 7583965201) (lf 7583965201)) (node (lf 8121147479) (lf 999917877820375110) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957261) (lf 139646433083399) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740181) (lf 9371927886321861476428) (lf 101716973740181) (lf 101716973740181)) (node (lf 999920078253867162) (lf 1153025967607234572) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195149)) (node (node (lf 1269907) (lf 9371783753541599313964) (lf 1269907) (lf 1269907)) (node (lf 69823216705591) (lf 1022408384273760268) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076843046387410583718) (lf 1153018271965249562) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391803)) (node (node (lf 56628540203047) (lf 1080959576134516782) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575462789254) (lf 124805575901216) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449927759) (lf 828759092486406192) (lf 7449927759) (lf 7449927759)) (lf 3441003))) (node (node (node (lf 1646727) (lf 1026920779524898870) (lf 1646727) (lf 1646727)) (node (lf 62125695688749) (lf 1144014369366933558) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 1022424880303865918) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543863466164280) (lf 140752388292702) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1812127763) (lf 1080983766396960858) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 1026940568519524430) (lf 31339772698647) (lf 31339772698647)) (node (lf 8523604059) (lf 990869989521588238) (lf 8523604059) (lf 8523604059)) (lf 3211543)) (node (node (lf 14832328845) (lf 981879284820557868) (lf 14832328845) (lf 14832328845)) (node (lf 12819325103) (lf 1022408384407977998) (lf 12819325103) (lf 12819325103)) (node (lf 8855486620552901755048) (lf 936856480001851424) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162439)) (node (node (lf 7046766631) (lf 7896125296833490157620) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 1022413883442593828) (lf 15638077641) (lf 15638077641)) (node (lf 13577312605488510992432) (lf 1153042462697816112) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3375481)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764097616855084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 9371972909123995729972) (lf 3959808043) (lf 3959808043)) (node (lf 100344827885064449117683724) (lf 1022431475763118118) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 811091) (lf 140751447654460) (lf 811091) (lf 811091))) (node (node (lf 11476770955) (lf 112159112151116) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 8486484160886587736122) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 1044959922079203408) (lf 119311441649815) (lf 119311441649815)) (lf 141304358887647)) (node (node (lf 84023517546404981246148614) (lf 1144040758250029158) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 66524279136281) (lf 1080981566367072342) (lf 66524279136281) (lf 66524279136281)) (node (lf 827491) (lf 7674674278363839266836) (lf 827491) (lf 827491)) (lf 3162407)) (node (node (lf 122058542629006) (lf 8855256906177794457646) (lf 122058542629006) (lf 122058542629006)) (node (lf 13624729795) (lf 1022431474555158548) (lf 13624729795) (lf 13624729795)) (node (lf 1958059) (lf 8560118002699601379364) (lf 1958059) (lf 1958059)) (lf 3424599))) (node (node (node (lf 172037) (lf 837765197262700590) (lf 172037) (lf 172037)) (node (lf 90673421238059478307651620) (lf 8412634131997808754742) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898083468) (lf 140749300326448) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121131109) (lf 140751985426494) (lf 8121131109) (lf 8121131109))) (node (node (lf 9961448974183116652550) (lf 1144026464598868044) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6863008549520194945170) (lf 1026932871938031692) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311374549144) (lf 6789140486433576091660) (lf 119311374549144) (lf 119311374549144)) (lf 3416479)) (node (node (lf 12416393367) (lf 8043591158634331406380) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 1144039658134372452) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8707908163813707907236) (lf 1153018271696814102) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3424565)) (node (node (lf 99517413531813) (lf 95665565319214) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 124809066496022) (lf 1630279) (lf 1630279)) (node (lf 1941733) (lf 8560081975002093977638) (lf 1941733) (lf 1941733)) (lf 3375461))) (node (node (node (lf 57349) (lf 1026919680013271092) (lf 57349) (lf 57349)) (node (lf 91277957943850287122169894) (lf 8855419040162426601526) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1080978823225868432) (lf 124807857881148) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8523800631) (lf 1153049061244076102) (lf 8523800631) (lf 8523800631))) (node (node (lf 9731956877) (lf 1026938371710943318) (lf 9731956877) (lf 9731956877)) (node (lf 828761849185206420) (lf 9371972922318135263308) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1810525) (lf 999917873928060940) (lf 1810525) (lf 1810525)) (lf 3162383)) (node (node (lf 12550627475) (lf 8412634126500250615852) (lf 12550627475) (lf 12550627475)) (node (lf 12819325111) (lf 124803965485068) (lf 12819325111) (lf 12819325111)) (node (lf 66527500755045) (lf 936838887815544864) (lf 66527500755045) (lf 66527500755045)) (lf 3522875)) (node (node (lf 88859811120685952419553286) (lf 8412535051706494795828) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047028807) (lf 6644269088) (lf 7047028807) (lf 7047028807)) (node (lf 7449731119) (lf 882802288551755824) (lf 7449731119) (lf 7449731119)) (lf 3375473))) (node (node (node (lf 1646725) (lf 1144014369836744758) (lf 1646725) (lf 1646725)) (node (lf 91882494582086001678942224) (lf 8412634134196832010298) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6241804357) (lf 118760007295038) (lf 6241804357) (lf 6241804357)) (lf 1040507)) (node (node (lf 12013707411) (lf 119855828107354) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1144034160575987790) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232909938767) (lf 1153035863346249742) (lf 52232909938767) (lf 52232909938767)) (lf 3326231)) (node (node (lf 14765211788) (lf 1026915281094344748) (lf 14765211788) (lf 14765211788)) (node (lf 140200551833775) (lf 1022424877082640398) (lf 140200551833775) (lf 140200551833775)) (node (lf 893027) (lf 1044949469739221024) (lf 893027) (lf 893027)) (lf 3342663)) (node (node (lf 3825606697) (lf 918833288083767348) (lf 3825606697) (lf 3825606697)) (node (lf 6107537483) (lf 1022421580024102948) (lf 6107537483) (lf 6107537483)) (node (lf 141303419314385) (lf 118759604322360) (lf 141303419314385) (lf 141303419314385)) (lf 3473785)))) (node (node (node (node (lf 1597573) (lf 1026915281966759980) (lf 1597573) (lf 1597573)) (node (lf 12550774955) (lf 1080962874669400116) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301387) (lf 1044959919260631078) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023669) (lf 17181638716) (lf 2023669) (lf 2023669))) (node (node (lf 13624270987) (lf 981896878013235276) (lf 13624270987) (lf 13624270987)) (node (lf 3691405347) (lf 8486529196882861523002) (lf 3691405347) (lf 3691405347)) (node (lf 122609976533143) (lf 124809335472220) (lf 122609976533143) (lf 122609976533143)) (lf 1153061708849987774)) (node (node (lf 12282159251) (lf 131950456012912) (lf 12282159251) (lf 12282159251)) (node (lf 12416639157) (lf 1026940569861783642) (lf 12416639157) (lf 12416639157)) (node (lf 1876195) (lf 118757188403220) (lf 1876195) (lf 1876195)) (lf 3309863)) (node (node (lf 87650737709102135901454371) (lf 837765193437495342) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 6778560579) (lf 140752723279892) (lf 6778560579) (lf 6778560579)) (node (lf 1071986468854513834) (lf 118758262145060) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3391835))) (node (node (node (lf 1220741) (lf 1026916381478387758) (lf 1220741) (lf 1220741)) (node (lf 792728653582860428) (lf 963870381587415094) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232104501263) (lf 124806918275128) (lf 52232104501263) (lf 52232104501263)) (node (lf 7852564533) (lf 8117504248913009967172) (lf 7852564533) (lf 7852564533))) (node (node (lf 783705509597364358) (lf 119855827861582) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 29140480991253) (lf 8043744298613848326220) (lf 29140480991253) (lf 29140480991253)) (node (lf 52233044189211) (lf 8560081960708442816524) (lf 52233044189211) (lf 52233044189211)) (lf 3383707)) (node (node (lf 14564139161) (lf 7527091331768779194412) (lf 14564139161) (lf 14564139161)) (node (lf 102816283967642) (lf 1144046255204139120) (lf 102816283967642) (lf 102816283967642)) (node (lf 108203214782563847118798918) (lf 7674701301061115166742) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408183)) (node (node (lf 8412490009117514285188) (lf 981880384332185646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 1022408385213284378) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941677) (lf 140748628918310) (lf 1941677) (lf 1941677)) (lf 3506533))) (node (node (node (lf 335889) (lf 98964972961844) (lf 335889) (lf 335889)) (node (lf 97318524477583) (lf 8855464076158700388406) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 15235481660) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 140751985573968) (lf 17114783975) (lf 17114783975))) (node (node (lf 14026940557) (lf 117656804851798) (lf 14026940557) (lf 14026940557)) (node (lf 1098977826827436180) (lf 1080976068808933452) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 761933) (lf 7010429358823966933006) (lf 761933) (lf 761933)) (lf 3293455)) (node (node (lf 14698373275) (lf 1026915279751987244) (lf 14698373275) (lf 14698373275)) (node (lf 12819292335) (lf 1022431474018287628) (lf 12819292335) (lf 12819292335)) (node (lf 62129454227529) (lf 118759067353120) (lf 62129454227529) (lf 62129454227529)) (lf 3309885)) (node (node (lf 8486285992611741450374) (lf 7527109350565335220276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 124807857881120) (lf 13490512069) (lf 13490512069)) (node (lf 17114718439) (lf 1153025970023153712) (lf 17114718439) (lf 17114718439)) (lf 3482023))) (node (node (node (lf 1384601) (lf 102263641718842) (lf 1384601) (lf 1384601)) (node (lf 11879702701) (lf 9371864826031473524794) (lf 11879702701) (lf 11879702701)) (node (lf 1531274456344330260) (lf 140752723623998) (lf 1531274456344330260) (lf 1531274456344330260)) (lf 17248919773)) (node (node (lf 7748434236364146507923) (lf 1035953267681312868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 1080990361923141710) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202699612375) (lf 1153043559927758862) (lf 140202699612375) (lf 140202699612375)) (lf 3277083)) (node (node (lf 12819062935) (lf 9371981911925203976236) (lf 12819062935) (lf 12819062935)) (node (lf 17248542897) (lf 1044959917650018318) (lf 17248542897) (lf 17248542897)) (node (lf 909387) (lf 127557845188640) (lf 909387) (lf 909387)) (lf 3490125)) (node (node (lf 11879653543) (lf 98964100202548) (lf 11879653543) (lf 11879653543)) (node (lf 6107521035) (lf 124809066610724) (lf 6107521035) (lf 6107521035)) (node (lf 9445818464107210014928) (lf 1153030368606601272) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 94566926450732) (lf 1597575) (lf 1597575)) (node (lf 12550758563) (lf 8043618185729653817398) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 124806381404208) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023651) (lf 140753058463804) (lf 2023651) (lf 2023651))) (node (node (lf 9887652990688889487364) (lf 1080976068271767557) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550840499) (lf 8855473085556978401338) (lf 12550840499) (lf 12550840499)) (node (lf 8191327264458147414166) (lf 17181638755) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105599)) (node (node (lf 1253401) (lf 1144046255808168048) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 9371981937213971415130) (lf 12416622745) (lf 12416622745)) (node (lf 1876069) (lf 8560226080294565445652) (lf 1876069) (lf 1876069)) (lf 3522861)) (node (node (lf 11476983971) (lf 8486340039101441851438) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 1022408384944848918) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584194605) (lf 1153025969217847332) (lf 7584194605) (lf 7584194605)) (lf 3539291))) (node (node (node (lf 122887) (lf 1144009971924451374) (lf 122887) (lf 122887)) (node (lf 1062944631225090188) (lf 100063611830326) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843434573) (lf 124809066774584) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443547829) (lf 1044953873959944260) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288473615) (lf 131950455947342) (lf 3288473615) (lf 3288473615)) (node (lf 33538661720085) (lf 9371909871923351961676) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357895706) (lf 936825693676208140) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260681)) (node (node (lf 1270046982567772170) (lf 7527109346167288709164) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 173726931304492) (lf 1022399588180606988) (lf 173726931304492) (lf 173726931304492)) (node (lf 131407143297191) (lf 8117504223624242528278) (lf 131407143297191) (lf 131407143297191)) (lf 3227961)) (node (node (lf 1368103) (lf 1026916380605972526) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 1022421579353014298) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523751535) (lf 1153030367398641702) (lf 8523751535) (lf 8523751535)) (lf 3457383))) (node (node (node (lf 79791760605869320014184452) (lf 837769595309211702) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781442908838841073806) (lf 1035927977907241014) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 679955) (lf 127550328954940) (lf 679955) (lf 679955)) (node (lf 16577781943) (lf 1153049061915164752) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 1026940570868416602) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796951) (lf 1026938369496236110) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810637) (lf 1153011674090078222) (lf 1810637) (lf 1810637)) (lf 3277077)) (node (node (lf 14698373275) (lf 8412679162496524402732) (lf 14698373275) (lf 14698373275)) (node (lf 17114325167) (lf 140752723214348) (lf 17114325167) (lf 17114325167)) (node (lf 132506789404873) (lf 14496006176) (lf 132506789404873) (lf 132506789404873)) (lf 3178821)) (node (node (lf 1384489) (lf 8855274923874838855732) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 124809334456352) (lf 14027399365) (lf 14027399365)) (node (lf 62129856913489) (lf 1153035865627951152) (lf 62129856913489) (lf 62129856913489)) (lf 3473779))) (node (node (node (lf 1006739467) (lf 1035930177802911802) (lf 1006739467) (lf 1006739467)) (node (lf 11879686313) (lf 102262635085882) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 1022438074846249028) (lf 1761367) (lf 1761367)) (lf 17181802716)) (node (node (lf 10182836929063844724740) (lf 125353386246244) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651925158) (lf 139646433427534) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139652943790294) (lf 7231862348601457147924) (lf 139652943790294) (lf 139652943790294)) (lf 3277089)) (node (node (lf 14966841499) (lf 6862999539014284247086) (lf 14966841499) (lf 14966841499)) (node (lf 17181425840) (lf 1022408384810631188) (lf 17181425840) (lf 17181425840)) (node (lf 614443) (lf 6789194542823244169252) (lf 614443) (lf 614443)) (lf 3244369)) (node (node (lf 12416524453) (lf 963869284357554228) (lf 12416524453) (lf 12416524453)) (node (lf 14698504387) (lf 140752723410980) (lf 14698504387) (lf 14698504387)) (node (lf 9445818464106941382832) (lf 990896377800671292) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p25643 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c6e0b08221043e1654270885910ae057c58d41619ac2058450d84e106d63bc634d8ed98c460cc26b0ced913fe058450d84e10b1a27dc2778a0502be0dac6b083389db3058450d865909c20dac34d858d13ee3b642728a049db3057c77844a58cc2046c183416186a60584198449f894a188424f46878b9a19bc327834b0d0d05861558e7f02c23b645024e7f9cfe27da787c66f0c961714343416193ee0ffc200859510b2215c0b0802b055a0ce4276836b14353c361b786949e1707ec0fa852c9e13146428e81d69e0f39ec3424ecd88223b343b8860f0f8b1adc3e185808e43160412787c50fee1c82782c27d06fd1e7635a879c9e071fdc3cb4f0188020ff20b0c09902c20ff61ff802a87f30ff41fc802a9dff1a14228c4510f2d3bf622085e89df70d0c1a589d3054a3aa277cc5b704713bde22085e49deb146c28e802a9de70d4c19a4ef188c613e42664eef8c9a13d434247758fae1dd2776ce770f9d3bae3fd87ce9dd3116c26a84ba9dcf16fc772c66f0d0d3b8e330811b060139fe27084f309ea28144ff815f1cfd3b861f989f69dbf163c2c182389dbb163c1984e799cf2160276dce8f141914ee1d9853a8f231efc3eb87909db313cc4fb4ed78b021e6c76ac7d70f913b4e14a83289da3083c14a832e8d0b19bc3424ecf89ae27ba766c4bb08223b2e3ca87fb0ee13b261f084b29d8f09941bd4ec58fae1c8a761c0eb020d0c4e189805f0e821afe3e686be85b300e40fa819903710b3e167861d05b13b063fa86fa828b118c2634143828a00240a14ebf8186064a75ec0f101de18aa75dc29f066139ae32f8e6a893b188c314849c9d7300dc099807c9d6f06640db4eb58096084c10a81d69d6307dc0fa82389d5b07bc1884eab87b2114a752c04d07ba01f2751c3e70bde15aa383c7f50e0d3a6e0258e9a9d4307d4025819903b13a6e0ec801500f91d9e3f987669d2f176c1af86949d1f16bc31d867a9d1b0f9c03e4e838fba1fb43a44e7580e212aa739c7770b021ad43e5415d88b2120a0adc15b02ba00aa3a2c7fb0e8939b633782950c9e0cbc74a86869c333a642844dff8ff61e8a228c6af0ff9112e225807508a1358631484cc964f087c1108b1b9cda1332586c5b70479297628786370b463a3a482c29f05ad184e0a5832b86a63a1a08bcb330656241430986170c3a18b431e863b1662284459386431ac22c3435b87810f5e1f9c3348b1b06120c2c5688a5d01520d641808173022e044c0834b1b8a1e135c2d0839d08fa0af42934b0d9666184c316863b164e35843fc8e9b161a2c6a6b0c4cf09ba137c74b8b1b15a21e5422d839d0d6e1e0423a4613865616dc5998681099e137426f8e9716362b443ca845b0d6e1e043f386129a67063412c818a99cf02740d1823e865725cc75186b70f462ccc7528ead06562c6c0a68af709ba142421e8eaa961b05343378ea11d4a131c2318b0c865725cc7568ea30d6e1f9c3d78781166619bc273832b1d2e1e5c22d86af0ffa339c1a186890d16193c2e68a5d06da270a673ce970f321ac43ee87970d5e1ff426f8ad10cde39d454f8d330c2616bc6738b2714ba143c31a82950c9e1852699c66f0c5a18f431d8b3114222c9c32182911d19339e2d285af0cee2c9c1be850f073a18d418b8527034a2842309cb310c8618c423a8665072a0e742a58b270a57145c295432b8656184c54f490786660cd430e87478b121a02309c14b1666139c59883531d060cca195cb3312e63ab473987fd0d5e1e5c3a384e70cde241c1068dff06860cac19d8b311422190c31e835d0d02270c2da8e7d15a10cae1a18e1906520cac0c381850c260a5414d813d1ac2339c69984bb017a048c08583f301623abe37487e50da537fe59989731d461adc38c8ead1ce61ff435787db0f2e139c33789051bfe0d1c7588eaf14ba1874153829d0d0228442d78b27037606946cc4dff96663ab4273866f1bfe0cec508863d0d0216d456883ef08b612ea757c20d0cde0d1c52e8eb118b22cc43218eaf14220a44319845b0c293ace330862a9d5f18f418b8eaf0d013ac619d8327142212fc31e83ef0d0216d45684e7389ce39ca73ac66f1cea3aa2757c59905a20dec0d18265045d3ab675684d116353ab6267814d09ae3aae74f8ad09d53052c1994ea78cde172c1f986850c1612ea750c4e10cde13e4586cb0d15ee19347504ea589da2bda751cb330f2a3a5c3fc87c31d362c6c0a68ea30d02186c73984e1098d3a8e74f8ad10b4a19bc2c385890b5e39c45938a9f0a1e2bdc10685cb07da1602739c66f1662190c7394ea18b961a1274fc5b507f61a0474ec61b09953a6e3fc8795166619bc2738b3109a2190c22d86850aee12ea74bc66f09ba2c6c273845b1d2d3a6673b87a29d2f133c26e84df16362b441f784ba9d2b1ff4749c7f70e8d3a4614883289d1f06942934e8d8a1e1852745c43d0a113a261f1856a9d0f085c19a4e85861619a273ec66f0d121ff4357879707de169473e860f09753a0e59986430cde0a9414f8e7514ba28443fc830b0c661adc740c7e70cd139fe23184cc9cfb19bc2e6820b0d0e39ee2c087fd1cf31fdc3e24e778ff61fe273ac2a514ba193c739c6850b962bda738c4cb0c520cda737c4cb1cdb11a4235802a9cd714642ec81d30a9139a632d869a8acb13a41f683b30871158e2b1807b0ac9) (q (ReplayFast.packedGroup 6 0x1b2e3e686ca8e4f1f3439346d58f9a1b523aec7cd0ed51aa63f286a88e271f9438946e98fca1ba236ec7e50db91cce3ae87328e3f1d7438f47938f5a1e4a3c4c7ad0f111dde3d687768f931f5c3e447c18fae1f523d9c7ed0fd51cbe3f6872e8f0b1fb43c247658fda1eca3adc75b0ec91dbe3ad876e8f431e843e047598f421d623abc7a10ead1ca63d087288e2f1e8438b470d8f421c32353c7f50d4d1d863fa87608ea31fd43a846f38fea1bca352c7f30d491c3e3f9870e8c2b1f8c30a47c78fc21852381c7df0c291c063ec86148b031f2c2c046c38f8e16020cbc703032d1b06380819680bf1b0c02f46bb8d82017a35cc6bb00bd1aae35c805e801f1aac00746ad8d5a003a354c6a9001d1a9e353800e9efb0e742d086350826027411f81a30a4d1c8e3378722865319cc194432f8ce60cba196c67306591a36337868c897f19c425f44c38ce2130a25dc671097512f633884bc898319c426045258a1e1492293c50f0a4d3dc628d8f709e9314647a44ec78b723b1a1c8c04d07213c2e28b8f0a9d8700dc7614ef9842e3be2777c5cb1ddd3ade0fa8eb69d47081c75141d5809607520ebc04b03ad076602581d883bb012c0ee43c5809a0f121e1c04d07850f0602683c0878f01341e341db8096076a0dbc039036d3a7e26c8e9e8727146c1c940b7808e02da2a4c5190a910476024811c815700d40554107806e041a296c5170a59151e28c85468a8b14642a245438a32150a2a0c5190a8106d601c81b4837b00e40de41b9807206e20ddc03903750e9e01d83a6874b00ec1d243ab80760eaa1d4c03b07510eb601d83ac8a5f145c29745318a2e14c27b7c0391edd3d6e2d68f5a9e13012c7844f7b8456089c65946a58d4a003a04bc0970b2d3de6232846700553dde2c9859101363bd27bac17302da02340554f738b4606941174f7187b60f841c94f6f80ca00740dc4f6d8092012c1834f6b8a22172432981c70a713da614282409ecf04a41894f658e621c763eb871c9ec7366c68d82bd1be53a461078e909ec3118427884bc8ef71f5c3bd4f5f89e21a127aec037007224123dac2c10f6a1f5c3984f5b806a00e413c821304753d663d987ed0e353a0e74186149eaf06945f64f5583c2305a79dcf3b00bd3d4e129825906713d4602f8f3b01453d3e1ce8da49e9b174c34a4f4b86b20bfa7a4c5d10a853d1e26b85088f2b1e543fd87a30a113d16765840a9e87175413e85f89e831f5c3da46bd8fca1af402f4f299e52017a79fc25503ad1b963f986e49e7b1efc3cd47db8fee1f6c30a4f339e661ba236dc7f50db53cee79886ba9e73037c0864ae589c613942738ae495bb2b7479bcb0709d22bba56ec4eb09da2b72760c1930d8f3b043634f358c6e1f763f687dd0c291cb616087f70e591b3e3f986ce9e671f9437e47918f7e1d2a29bc65109061e4429b4f318fea1b1a797c4e716013cb61ca847491bf237c46e807c95bf13c42798ade9e571e0423c4f298d7a1f943bf47098fca1c22793c0d300f93c9609b807c9e0f0a24143807c8723118c1c883c09d9f3b3c265859708d611a410c8ed9842a00aa3cfc14b1d0d0fe615682ab07f11d3e3a7875d0f3d37fe32b85d70d291f0e33983470d65103e6ff879482c3103c0b089e08f1f3b6434a468f8fda1e3a207c5b513de1a3c2db8933041a16bc506850f0b6a27bc2d48a170ce616644fb85c1087e16043e187fb0f5e1dc43e785e90c6a0e742938229081d3bae2c085e51dd61f0a780c5bf09e219347834efb81b201f276ac75d0e9d1efe3eb87be9da7160476a874a8e7312a473346918ce60d1c769468f87da27da128c46109c612ea0b0c5890b0e3bec5028161143609442da89ef09a61a7c39c425182c2286c1288f250d221a3c7804f258cfe133c26f873913dd3c062cb862706613bee0b08a1b09f6094229dc5110a753b8632585c50d093b3e2c88625099505860a581611e26261a737c5a90d4619ea3fcc2a5069e0ce235bc3e300f9058677d85cd0cde058442c88571de6274c327868d0ff21adc3d18ecf0d5e28140af89f70f2e136474589ee8f2f39bc19b8e7105560ab478046af88b6058477d85cd0cde3bcc4e9864f0d1a1ff435787971d9e3b8425d46f18fe61bc2791c6ff0d7f1afc02f4ecf899e216442b84d1140a057c7378e7109a228141fd8ece9cdf165410f82211cdd1cfe3f2873e9e43052c78947438f421d0a78fc46109093c762d585f69e3716fc3424f198baa17f23e4c7c90b013c5e2e986929e2b196434943fd8c520aac15683fd09993c4e10d835106693c4610d85969de7052c73f4ef184360da42ed8ef0963716e458d4ec7842e2c6e054823c8f571fec3ca468b8cde1a2a39cc3ef0ce205847478a0d0b423ba41ce87950d6e1dc4205843d13ed1c8e2e5868a8d6b174c34c46b38c9e1a22358c6b50f5509461a982510b2a052c19a425184a212b60a58ef284a3052c10d8987163628143388161095a286c2e68e7f13a6193c1a5868d0ffe200435886b30e721c8c1a9821b130e12b450d8e7f13a60d2c32785cd04120ccc146818d031e042405682ef04a20c247634e7f854a0d9419944ad8b1e0dac6b08623066512a62548079095935861b5869a9637216442b815f099a18a4593833682c3058458d8a1b0b2a39fa58dc1610b1e2c6c502835509c21a6c32c84e313fd) (ReplayFast.packedGroup 6 0x57c593833887fb18a41fe4b278b2a2c9a867cfe50ffd42b61ce90aca19b193c77250cb87f61312864c1ff0379180601381b88bff18042c185fea18f103c7b450c589ee1a6a861d0b50bc90ff6266840107f93d7e3268f5ea183155433250bf82be0cca402ced5100a3b9285ed08b0a4942ee062826d013e3cc439250b9a11619922bccee50af20ca285bc667216b1ecc3e950b38f921c0a858d02d1dc942be7a0879a882742ac20950ad8a46102c855c7770f6d42a615a8700a14f08040de50a587c60eb2851c28f0e0142861ca840aa13f1e9c284509d8b7e167484dc4430bc942661068328a12f09942f350958332075283fc5bf0c86155483f8ee4a127188c1685083a1062002848c7ad0fa13a0e74187fea11f1554292908b0ccd42362aa8522a1171eb43f450898546040c1695087848208f40d68219005542162a68522a1071f042f350819dda1a127f6c139065d16ce2d98feca0ff3bb42f2507d817a064a217c5d904b9109e2178587084d41ee155821f066d41e607f83110e861b8283bc535039541d6372810aa0e70b2c08345a787d215a4298856b0b4e15a2377c76f0ddd09be35d872904dd41c606c8454a0df107c22a506d821600340e4442b89b610aa835c07b00e6114a834c3cf0d79419e32f85d903a6150a832c5870b2a08e2831c5b720c318f43404305883210842cb42fd860a188c17e505f840e0fa42b6505d8f7e1c0a820c0cf2081416e07f8009013d416623f84aaa0af1b2404f5055839a414e3878704a0a31c34370504f85ce06540e6504d9e621b42825c0710899407607f901d02191bd60738141021a1ba437a50498102027c0a086f10d890c0e313861f0605411e7728e95065141160fe81b8a08707fc0db5033824640cc07386d30dd2043235bc03b0d6d410604580aaa07f11d43c187e89d071ecc333446d88da18aa3ecce830fb140f6338866f164940ee33490398e021f9a81bc0e7021540d605f80bd1aa940ce04280b099b3032c0608cd8a06300bc019803119fd40be3188639143540b63d987fea05706540d35029846a06da813cb95057e2ff2797cf2f1615409610b900b2047187419b502188b211e280fc0ff203b1b6c373501b8b9a1a3280cc63d053e19ec2c48336a02f10f455d50158b423fea809c6430d1140460e98306a01f182c2bb84baa01b29f421e8a72a01716dc33d4fd38c723f4a804c2a5069e0cc2803c1a50c6e14927e9c63514151e3e34f835586aa3f4c3c7867a9e1b196c2ed8f0ca00b18f433d5003842608f2800c2130b2d3ffe06180a29ffb116c25e4ffb873a149a4fac9ed087a27d27c9c63f1f253fe631f852a9fef15ec25d4ff5811600aa7f9c5db1f9d3fc62e689c29fcf0d447f34fef8c9e192459b4fd7852a3f5a7f6c1b30a593fae14f83328feb173c3fa4fe98a96150a7f3c21b1d753f963d986689fc702a42dc8fe1842609dc11e4fdf8ea61b7407f4f239e46064a7eec07b00ee12ca7edc45909093f661f983ef15613f5e14789de9fab165411e41db83f2076a3c7c5830b121e3a7e9c6170c3a3b7434a4fd1853e0b4a7e7c35f0d353f3636d86b89f9706cc2d985309f9301c4259442b87f610aa7e3c5b70d013f1622c84749f87085c1984fc187f6136c2654fbf8f0a1ecc3ee8479056a19a27dec3d503e63ca679484489f77137c340438d8c560e341d246938cae175c3494fb986a23e62215c5b9015210aa7dbc6390fb9120e73b84bb0aee1a121d7c3af09053ed62a583af0a813ece3ce84bc9e1715042a385830bb23c2c7d981d48f2f055c3cb4fb3833214b27d8c38907813ebe2d0863508b2135c7d6c39d08ea102c3ba87869ae318bc2308ed09ad70d7c6ff4cdd9ae235ac2198cdc9f5707ec0ea4fa99e0612ea7d3c5af0c7619e23c5c78b0fcd3e963ed87fc9f471e743e34f8d8b5e3e32768c39d1da13e8609b84b29f3f081c2b34f9d842e0cda7cdc4830d1e1e627ccc21b06613e5e35d872904e53e562a787fb8b421fea768c4d51da21ec27c9c1b305a13e463fe8f030f613e3e35386d09f1b18ec2954f8b89a60fbc1284f5189a63d427c4c35f0bb61a627c3c5231f0b11d47c1c7890f6d3e0632c8e968acb10f42b24f7f8ef61e6a7b4c4d10a113d8626f85b50cfd3d461f784ba9e7f07f40de4f39840a159a780c45b1dd30fcc25d4283850609fc03e4ed188ea3b363c287989d4f18c43324e918d761ca413a4e6d88c613123fdc39d0a451fde107832e8ef31de434784828feb082c3e447f39cf21ef23f6c79d09751ec61f787b08fd719c476647e5805a3d423f1c66f1e0114de28885368fc313cc75347df868e39b22b2c5c70ac91f663398e908faf010479c47d58b5a3da23e6c04b1e7d1f2e3378f6084a319c412847bb868a3b42359c66f0d651ec63388ee88a47143c29140ff805e03fa0d4c031035106ae01881aa834f00c40d3439f80660e7a04fc02d013d028601680a0814700b4051410f8082043a086c0410219044602081108217010408540af807e02ba058c03f016102ce01f80b28397010c0e541cd808607320e4c0430391073e02181ce876f01141db43b5808a0ed2344c66f0d1114e62888538832f1fdc0cb47838fee1e0a3d6c7f70f611c063fd87008d831fec360478b8ff61eea3b5c7fb0f151cd63fd8734801f1f3400747158f9a1c52385c7cd0e15))) (q (ReplayFast.packedGroup 6 0x3fa8a5c38907ae0e928a4c41d0899451e1f084aaa28b031c20480a0a2870204050514180fe02ec058513f8db61bec0c9513d8cb61a5a834c04520d144ee008801900f9416e798905aa2730104791513787ca122c1e042c5858a06e2166c2070ad1024608382c7059a18aa047c08f0122165a89ac3e5026212342555133849a02ba155c1f5055544c621980b0a25b01cc03d80ab004a0e92895c3e508a9448e129825b0b2d0d36193834ca243038415e80fea23f079489145298a520b6288ec029037139d603a8e749f6307840ca81aa9d1b081c0ff852c812b025412980b697a70f5c7d84bbf81b23a325d9c25703ae008c05b4ba787be106c1d247bd810a02ba3d6c5250f5a1ef25bcc0931de92dce02480f3139f052477a4755a2422fa461b82bf17051d4e05e8b728d970f2483790da867f16dc30c867b0d02164c28b851b0446137c1d586cb067e2f543a981690ea91d4e3658bd1067e16dc30c868109be19ec5bd89cf0ea60ac415f82bb178e43b45e649cf8a2e146c1d58bd50b26088c0b38755847a2d0c3aa8bd90bea41c41f28bdc8eab102406380a28ea71b2c28b85b70c3219ec2c985190ea62f842f88239040215a41f48bdc8ea705ac05286cb16f62ecc07085170b6e186434084df0a360eac5ea8bd10cf6189c11186a306822e243a9875521e21b7439382d705a603fc11a8ba706ea016c02a8bcb17922f4c123826c867f1b2c2db86190d02164c11186cd0eae0cfc5bc823f047a411415889ce96f3059c5d9433f8d921b7436585b70c3219ec3408b7902d22f445bd80e1067e2f345dec2bb025203fa19fcbd10d9a1d5c1118375067e0c9c5e94b7996f21b2c5a14b798d9a1d5c04e8b789773048406f810a96f316dc2c9823d047e411415886cb0446273e1a08bd08d97145c2db86190d02137c28d83ab0b2644bc33d85190a3a088c5bc85f1139e08fc0fe9045223a059416581030d9631845de8c4b169e30dc01983d3018644a409581f30d921af4021803d180e3ddc12b81d68d9716dc2c989cf047e2de482286190cf61a040fe911d0596059415885190a2e17c428e8223223e09dc1bb834103ae1d4c3aa873f0d9644b48948bb9177e44ac5db512d96962d445a3912b825607cc891c2e10621447e8958bc4a23b189c30c837905a52e2628c8b89073a2b5c88ac54d15a52e262aa854f073a2b424e7c5190a2e16dc30c867b16f217c434084df0a360eac313816702d208d47ce8b89139d43c628b8519188f2824506855314152e2630c862705ae145c28c851d04460de413b827f06ee075c7aa8b89186e31045dc8be921e230e415f832713b52e260939121222a2e245f68c47176944566038bb7188f03848964b89a0561c1c384873d0ea60c441a082e1188d273e30c862705ae146428b85f10a360eac30f851d16fa2e545c5852106f209dc13f83771706075c17f8b8922422dfc17089cea1b7447464183d1191d3d5688f8f5517f93f7e15f902a8be317c42b14b798a2e16dc30c868109be146c1d58593225e19ec28c8223047a08e40b380a502d22e9c5bc8c018d46158a5c3c12717212de68918b8718022de488a8c41172a07fc7ef4b798b16047c091812717222de425984a921b60f9424685fb15ed445688a913117062e2c5bf8b8121da0f4c02180c905621af43a98340a2633f7c03d807703fe12cc61f4fdf8a2e14740dc82b122623f7c07080df173144c60248ef501ba3f7a758c6e10eae0d025d3c593225e189431385170a32147430c804b1d62076416c8ef505a60bdc07b4b87a22a146428e8c61183e30dc5de8b87189607c406481ff21da049c07083d3056203fc36f86bf008601046038ba705ee0762891c6270a2e147430c830905a606e47b7807b00ee3bd425980dd18ae04ac184912306821d4c36e80ff172144be01c8035047d44b609391211fbf3f7c1a0512b98c2189c28b851d0c320ac4168834120521d545ae86cb2253030c893c081013d411628b851d2089449609a84b2a24730fc62b82bb172144268848a12a24344845c382b916f9448615d82bd17d9447e0f681e717c944761ea83d318f5446e06180cb16ad446635e86b90d92416e36d905aa22f108c1d55115805e00cc5c54af795ee2e4a889c2cb21d94446021803f16cd443e04580b684df178c1374c01980230b40f18c16980307c40f38c00a1eb0f6c87a510d97ba326e64685051935442e09b83db09652bde28c8b95171e2e045bf85e3171a10c429a8af69f3f17cc7cf507f8b3641fa884c54d142d441e2a78a10a20b41d437c50ed8a2e147487651038e8a1caa880c52117a943fe091810ca1fb01140208baa9d2303247484c97991a141c64b50fb8a2e147410081b89f0f16841ce8f86a1f3138c23084bca1ef145c28d83a8a1eb146428d848b078909be124826e874f106c1ef83a685030a0410385f8a1cf00dc87350f387be035c20e8454a1e32fa42908c3aa0df035c83750ef81ae1132876c1ff037143ae5e68bc7057a2dea874c1f703ad439e076808d1de93c5e34e8f16a1cb036422950e38c761a02870c5bf0c863b922d9c63f0b65437e098848f023943761c483a8a1b704c424790d987b612ba86bc495093618aa86ac1f903b13b0e0968ec2855706640da421f8556087c1984fab8a923eac2a050d38a620804295508d8c5e4232868c15f07fa) (q (ReplayFast.packedGroup 6 0x1ec2916c4f31e0148ae26c86809fef1f747818ff6a45317347724f498cbe3d22913c4e11dc115e63a487ff0af148960c8818d012602da911c4a1093e11941e1522182ae3a7a90fc5db1e21487632c84f70d2d486e32d837122bd486627e8696a42f13dc78a433989f60dac0af83389ac3196427e8d60a42b13ec8c6c14d2319407e06f8121203d484e8d98faaa42325b42a78972a41f1104906c4e5218e4282216c5950859482e1b48f98a147192485150a189a24282904c5d70a814756323903923a940062db833f2001481e1f083ac9ce739cc8ba520189ae48027e7c6590bb63f3a902c7c10f51480e13285eaa3af135c31891d70aaa47f47a0860b0fde19927e7c4fd1f9d480621e84e50f2a1ec28ffc03b007214c281fd03f0cd147f6318839d1f0a475a207c40f0f6147ee89583e51f9142862728f009e5b152c8504ed18c621e143d9866d0cd2152c3058f2d0a55121622d8ed0847711642424199833208ea8fcc5110b8e0fcc3e451f7831e3b0c820816aa3eb47548f9d1e908e947c604e816ea3df052c7f551ed8b2218aa8e4c9b903a62c7a1d1c3a30c5515f622c91c8865315f43088328a3d714841cf47f982be1fe28f4c54b072a14aa38ac04b009a15220e4c1c90e2a1baa7f2c6491fc914e62de85530c8a14e280fd01f0215479e07080fea3cb00bc019847aa39314448e44f839f06149a2efc39d0c6a143c1f784d50b3a3d043ba87c90ff6177c20551e386da40428f0c0f908f1468e28791a2a3bf11d43e3c7890f8d4776231862aa3b7171c3e242a9855200aa8eac63123a911b615582a70949009e01382a708d9476632f8546a36f18c48db51cf8b82473a8ebc39d20691cee833873b1cd5054e2da8152a3ab191c33251d380ee15b2306c59f034a155484785250c1a1ed28e8c59b0aaa17928e7c43f0bc9473681a9091a12217928e5c09d01f205c23a7c74f2379472632887dc9fd33b143e0824f0bce06fc7f446ad8e1a1ab28e3c0ed020d3f963188fe4a37b13548de45958b0e165411f4e69807200d411b436f8bb60dbc73444858c8e12128e2c167046d470e1ce91ba81ab035405551c18b4a1f22201c1ad047d0e2e1c58402964f0da410d833487fb2c9c1fe833686730ce42c785950d36188426651bf8f8217a28dec45b23793df67a087751ef9423e2cd908ea37b0fbc26051bb8b36155481a90910bcd45962e185e686c70d8c8b250a1a14214aa8dcd19f07c60e928dbc6470cd146d609a8106a36701341df802aa36307e40eb51af80f612ba8d6c58d099946ae76b84c0885f074c21750118cbe40428d4c5531651469e02480470321434e8a5852b07ba434a8d2c56b0a59434e869856b0a550f8e8cf807b07c606d429651a38fd24686338845b0fb53a262968e890a61467e29890d303690d9e10d836706713ea67af846109e23ea43fe473b840e0f742b645ad850a16b42fe42ed85da093c762873a998f367c1168cc6a127185c84944699e821f0429282270bcd056e234815b098e13242358401005511a623483ff098946761fd80a90b7210b27cec29f1f39466e74190e0a33316a47a686170cf5465e2df859b21c2155484151958a9e3daa8c9c5d5042609e42d6825d05b208e28c8ce6b229e419a8c1c6370aaa443a8bdc67f0cfa160c30b8694a16f42dc2f351738b4618dc2aa910f2116401a8acc55522e51eb62cd854d0f5a45628b9c34b221e40b487051598a9a3daa890c35d06fd4266148833b2131443e18586490ccd1fae1f787ea9cf719bc73d40918266024283cc12920f120163278804a1c704ac83e45a7840e169a768c6351da143362df90cca1bb04c48c15095862e45ca846c12922411dbe060876e9fbf07847ef4bb381a22eca140c5ad050141de0f39076832f14540cb46c18a2a1b020aac5b102a912460988490858b07fc162507383f64562815c1e1205540d62cd908ca05304cc8394fcb83fa40a276cc0c1206933660668cd88faf04843eb47cd83ee1f323ddc6730f7507d60fa909487af0f5c86e40cf819e443a767c3e121ed18fe31f8fca9d6f00e475b4805868e20143484e7b8a2239ec78743a3854645ea0aac4df21c50546054851707f63b3c216859702a205541d18ed8a31f13748b5518d87f6136c264518ba29615023a7c74f06593e4e14e83171f2546261f484b29e4b080c792518783fa06d28c2c2050ad91246248811ca3070bdc244811c9ff30f942574097836a3fe40db409581a202dc04a80968d8f1b1c75f518184921ef28bfc41f089945f639386fe977f08145df517b854200aa8bcc10702e52e9e1c48ba6a2ef034c226415389be41820a7c153029e3bd28bac3ed081545ce14e82d0a2e30f641e1516f8012042a8b6c67d0cfe18f40b0516b8b5e438a8b4cfc30b6e187434047479d7618f43a35167854a0d3c7e15165854a3e62842c59b2109458e23184f70989391e10787de99e333c472984331c8d45861d9854f0a6d39b627c8e6ca2bf13ec34b4f4d8d423d328aec07f0176028289cc195039140ce04280bd024640cc27286f4a263006c009813507ca01f23b7c0852261090601680cb024644e202fc76f00bd08de11b858904810e6603f80591e620e64050515b8dde0eda8acc53d03b1455e29e915587ba0f0a8a9c3e30751454609b83e9095d453e1ee83c0a20b44140c9514da27e) (ReplayFast.packedGroup 6 0x19cc8318e85061619a43f48783250611e409c80f902d93a1650c8a0f1cf7143c81c90b895cf468c4b849f381be4072497c5c108824742472c4dd028923863078f50861b47941864805888616742f447578b7e17923a4c5cb23811b363248e84861b192433286690a16142406583d506191ab635885798876142227cd17d0325131e27689f288bb00c43568fb085e3010c02082f0832f065c3248631099109e631e867c838b18bc14a830b034a426419d92890e91065e2638197068e438440186b1038a18ec8b58fbb099e09e41a0d2ab155909e68b584cf0b5e18ec1a390e10ffa3a4c3ff87b310021f043ba85bf0c920a542ce84430bca17a42a5852b072a102c20a857f018a0cbc348822b224e1b343ab83f1068107161a390e10ffe1ecc0e292770c9209e41f8c6311d0909e650081531581071687088030d62110c83f84d715ce14220cbc4c7068e1a0c324829505b609e431d85af22d639bc7dd84cf11c2239456190c10c621ffc3fe87850f663b448f4866506120c3c18580f90a96280c27c852b0b660b4c0d183952296259431184751e1608342d2845d08be045c07f85c51cf61b641f886a5038a065a13cc4c7068e1924939862f100a09e495a830b0cd21f9c73b8ee50b9643043518f61155909e62d0862f098e192426b857904f23e443ff90c084f316a4351900504f115e61ce85a10c5e192418585790cd21fbc3f48f410f063fec15f847c84f31a8c2029271125e1ebc13c8e7724fa260a402c4c7100a473495ace211406054c5614e218b521a8c7b0900513d1201626b9273100a172c2e685bb080a131c1a391cd073a2bac2d486a3214a4014710835d130520162d1820d0a1e131c1a386490ce63b9440288010ffe47047c885a90d4640144f94f918f6618bc5018f910cd149ce2638649162a16a43518631200a280418591cd0cd2258c3f392731cee49f41ae89b2a53f16741f78f2d88863cb42f2510f8c66443a573c4ed15cd43061a3929e861b0c3c1868f22991719cc106859f0f91132614a867309a2139c22d90c0898f494493a918f09ba0d1c32482950ce605340a2816d095203e422584c721c21ffc31892772566394464584d70fba116455c44c789ba132483086810c3618b426384e10f861ffc3d98649052a19cc95a866908b20c2c4fe44c98c920a5433985870996132422b84e10f861ffc95ac7850c621f7423c850f09ae2b2a959c44108862aba4f2c44313c94a2e317928aa56316dc80252719d1e24bc4f48a01140616dc93852af842608e2261c57709854ab630784c09d1713b474552ab89da110428452a98b521a8c7a152a786ba0632952c5d10a894176288905d1ed54a8e2af865d0ba24a861de8540a24309f4890529f9dca172c57551df8a1e0e748ef529d831606341ae80ce9c8f1734723529b828e04640c652998a2a0a5c380526f80e249ba94bc14d02d94a56096811ca527172c53e51f58c6247d2948d1c1100149e632e9278a50b006c9425263a4c6200281dc30b20754a3e083807703714a36318839d2069473619d8578963715548e6415196360542945c55508d14a2639782c0a36746cc2a4528789ba1e5a6b0c3350b1e3582810c63120414a1603181069f7716d47dd52839e06116c260857b23414a060248047031149fe25984a2a4fb0d2c914525d8c62497293dc69f1d1d49e6295914b1e1545ee34f917aa47f1a7c26e917a9fcb48fc870457986160d1c14a86431fca15e293bd24d21c149d626e9246a4e71a8c91e428183fe3b7c1404805841a0cec4025271850a4922937c115244949b634f9198a4d70fb42f28fb50871104e2d4863b082549a6288855323a9499e8518e80a4cb04bc08e50c18f863fdc3ff85730fb942e631890c088df11bc81ac555217240d275dcebb0b124012931c673041a4702736c3fb09b239b28e0c3ed23813e563188f948a73071c29c525b8236198430d861d24b514c63218f1a88db18ec298846d233d1f2e3e584511ebd49862d185809fef19c434287ff1fee1ff28eac63108b2475292fc5190ac632a27accf591ee547d622c91f4a3d31ecc3c2863108fa47a4332525d8e021e043f391f4a45716d49155103852208340d2832d22060b0a78cc27d1e31411e1a485cd041e411a795c63108b21c04795525b894e3b8a92cc267232d495e31d8e6ea4ab04e40b7525386b23b8a928c14d1d3d493e3ee879909753b3623c8ecd097549362aa924b8c8618c43ff87b30cc949262d08ffb0ff6068c2a58edf0bf1491e2d486a30cfd49163a287aea4870a7418b82fe843b08741315241862e0df291fc7fd1d26426291ec28506fd3cce7998110a477163c11e50cb89b6432a8edc51123b52c6e2c78b1aa4730d24914523782ae39fa253c4a12216129a8cec4db233910be1098277085d48d62cd87c8a34b06d41f191a4976707dc5d952338c32145c75b82d0a42f196c1ad8f4c85530a9c1544145829a05128b1d1630b1a485a918c4dd20c513e631d852c89ef196427b8f16828b13e40a2518b88c613dc26650c5807200dc16b50018cb243127c8c309073a18c43b287851ff6068c16780f908f93bfe7c886888827174420945d58a2217240e387208abb3bfc3d844138aba462c29542798b420e742d485d504f2400410983eb20ca08f40d1809d08263fea852d0a5075a0f7c2fb522f8f3a)))) (q (q (ReplayFast.packedGroup 6 0x1bde00786f7027d3ba623084ef1dd1430e3d485089e773cec89450b587de1f22852c51724bd426e3139232a0ff0f4c8f5503b817e4602217c357085d405631a90149d530d4c75447fb8c6a1fea803c5a3200d03d607a90dc858b16a485a419d833a0b12738c4dd02ae0cdc30e907f1ce13efe3198fbe80e701cc22a501d84ee4aba796c0730ad93cae1f784d308211ed62d19007034a1ed278bc54f16593b9691280d10321310e2d0909a93f713ec1b08696851319742e885f90bee150414483bd08991e361f2844c8d2f1a5c34c86170e6b160c33d446f8b6e19fa177c5b52009071609c816a80e30b6c33982950c9201c4177873508de1e34185845913f6071426786310952134426b8c9f13d21c0493a8fa70fce27b485c89ea8f1b1164318878c88df27ec39a81c5099e01c432482950ce6135c9238fa7157611bc55c49fb8e6a3d82140c28505011e368db87e90fb6310c64f8137235e0c8239ac69f0e6a071426781970c920a5433984d109ae2b1c923878c8e6b1a7c0e284cf032e192492384d124a21cd459142ef838a133c13c869f038a0bbc267827885df07140cb8649052a19cc17784d702a61a8c3c6d18f203a2b62177c1c5032e134426b8153158d071603884a90f1a39940e282ef0c92116422d84dd09be2adc7478b0113f60e742e985a9214a39024fec44b1cad27ee22c845b16022c0c9468ab68f1b1a7c17746b583fa0e0a1d7c3610d690bc61b08e2e838b0ebc17786a10ba601c43188649052a19cc2d49275248e39bc80284df23323a3c2548617214a0d0c64f8f171c821f6c27087e905e219a40e2830b14010ebe03884a905de01c43188649052a19cc34f8c9f1d1e1f6c380878d0fd21e04334866508f20c2c2a580f91dca27ec50889fd0cae1a4c90484e1075d28462a9854f141527f65048e7b142127ee4fe8e7b13f53b96184869f200a18f42c182d30c462b9e1b0869488af0d846ff42ef832e01c417787bb24ea115a177c0710952115c5738631032e192414a86730b521a8c85a8e8f193e40ec1774e858c3632560a68fc095cf115c356c4df248d136626c856f8b6a418222bc19700e215bc22c8b110f76115c31886490d5a2afc946918f16151ab658884db07f6432c270918f0b6a1ab458547738c621f6c573456f80e212a40cb8649052a19cc7728e850a1e15bc2bd8573192a327c33b867509ba137c79587370ee61e643e9825116463cb45634f2b965a2b3c58c91750886138c8634f0b8f463da2742c673052a19240cb80711dca18c43ed91d51e561fa42a580f90cd20c241858e851e16430c31887dd0f3213748ba863b0b5e49728bacacf1f162c62861d16b165a283c93490610c7a418c16782d31652160c75b86230a853a1631886490ce60a543ed87e90cd20c2c0cb84df02a645ac7424ee5962218c473d8b0b231e1cdc31d85af160e3eec3b987d31dca2afc2b9929e890f011402084868f77116c22c8b068f231e443dd50c18b5e47fa84dc39d2135054673484db02a1422e2a78f9521163a9a85ac6a320093f2603a8fc89ce70fb4739509b887a45d283fc5870d0140e62cd8555217242d477b501d88de2b3a356d03521720e543f886ad084901c647280708a5716f42a9852a9e9b152c9544ef78b823bda710c5af20091e9632c83611e990716318839d1ec21924710830b038a19a44a687f10d5a16b2237c63108de39ea3c5c78b1d4d01c67fd80708e6f16bc31d86310f0a1ecc2f5430d872a152c7c642f18c9218c422d84d1052a19cc8d087010e6e1e943f4878105e20c327fdc69f1f2319641b092189dcb116c31891a115cd14ae8618ea680e3065c0388ee50a56491c35184df1d1e385c5638b19073a481c7024ee580e216a431881970c9214ac92386a309be3a3c8028ac71632281c185833b0cd225a43f782851e824922295d24709be495c2954ae78e021fa43c085eba3e63a9a295c4d108b616a431881970c920a5433986a3200a0bbc18586690fd23c0c8d090a10a1e2bd2177ca0f23be27c2038c1970c920b6c177807116461cd426f8ac70b3a4a342218b190c7616bc5738ea70fde1f042f285c115dd01c631881970c920a5433982db08b613442f584df1dca18ec2d7852b0a963a9c3f48f03234215ec25d8c5523120fa40388455179e141462845eba2d6134422d8631032e192414a8673203a3a1418586690fd231648d042ef832e192416d82ef16461cd426784df158e16749468443163218ec2d78ae71d4e1fbc3ba87c10bca17ac2bb85c304ca10444dc809d045625a41098b0c95cf152c2a99279163d1cd6318916b163215542cd90b9251a40d43f78ac7072a3d042da81530a4a281c0d181a512d202a421642ef88fe18c40cb8649052a19cc16d845b09a22b9c26f8ee50c7616bc295854b1d4e1fa43f3878323424a0c39a929923ca11e42898327027a04ec17886a5001e1b6437587d705de0c3c18580fe8a57134422d852b072a11d43c387810eea1f0438085110ae649e408b929f15a93b963188f911d4e1fbc3f487c12342143c2b78ffa95cf116c31881970c920a54339916b1dca4074742830b06762b9c334501d8c6241840a985991f223a9c3f787e90f8246842878ffb8ae62cb484d8ace9f23134422d8f0b1ea32b3c9008af49e1718c42aa91df15b13b968b584d108b618c40cb8649052a) (q (ReplayFast.packedGroup 6 0xff619c815f09c213b445f88bd07f91a667c780b08673094455384ed14f909461b0814d09c20ce41288a8909d229f219cc15f0672188c314869a88db2a9c48f891b21a106f6915861d0661009e0de8aa5004e2c8448b8913250d06f60de802711ca2c82200c4d7188506f60138b2109ba2c3c22c81bd166e1934339916b1656143c31a846d142e0a443ee87ff0801133631a84d723bd11b60de916b165618d459b8b0f09d61d240a987ff15ae1e147e24401837a2cdc5878eef15f506f634f81bc84a3462c2c69000837b0d840138b212436298c27d869316623e244e381c7243a457c34c8b0f0c4216342668afb02721e44200407787e6094479e8400804f49f459b84e700ee137c56b87b10f3a200c391927924fa2cdc273807709be2b5c3d8879d10063b8459885190e460d0c3cd8f41096a1f0c1a48a63138e197c833842f1cd6074c2a5914b24861fec59585af0c76467c2368029004d01de93e8b3709ce19c48b58b2b0a1e01dc4bc9063142e116c0de87fd1e0639f43d88a6315ae459c8f890cb154906f693e916b165601dc4bc8635166e139c3918ee124e62cc455284c90692298c21789c680ef49f459b84e71b3a2a9438e8749142e069419d851f044613446cc81bd00f601dc2598e108e932cdc3e18ee114c62cc432f829d23311c762878d9d154a083493e8b370ce2245448888010d22285c0a98ad70e922bea348c7fd1d261ffc39788010e3a3d042d1820d05220cec31b81a5200e1a4411782c124320b0c29383d303e23d9a6ced27d166e139c338927322d62cac2878d9d142e134422d87230ffa3c0c7fe81391cfa39fc5314e7d9fde43726cecd9d138e49f459b927309ce1d1c0a9834f15ae298c2698fef1cf936767f3821b22d62cac1118a17034a0d448b5927d166e49cc10f8331037618746ce8fbb09a62b5a93ec9dd09a249f456b87b10f361dd456b8afb188649ec59552838c76105293ec4e515f549e69398aa4a04716dc10b90230d01044e1ac8112a3e349cc8f88aa4a4e73c844e3834b1de6298a8f8d27312f208343fe8e9310021c740a984df142e45ac148833b16560cb42d181a5027247c411950cb9ec21a7c59b8fbb0c36432c0a98a1705221c8c3fe8e93213225e47f189c724f21fda391c72315f5432e27084e721962c8293cc13924ef02a426f816ea4e70d247f189c68a770f641e244018ca214ea1d1c63d0b2210041d151eda3da13328b6c33b22d949c6325868ca46b053491a526989ba09e291ac4dd133e161c74e867c9f6f116c7db45718a1e48d220ac69f0cf5103620a85710819498628c85170ad143361a390cca4bf0d6c34f92b10cb618f418b869f24860b447478eb6a4bb1a7c95852578a1e19cc1069260a29f16a4802438f8a92150c1c7914ea0f708040db4faba0f60ccc19a861d0c460ab42c4858f0442467c7d583890055130e73b87ab08c213c42618f5e8a77171c29d524d811a00aa8ccd16b248e18f48309063062e160c1ee82d09e6f2b9479b43dd9d6e15241ee8542a2c30a748cc4fc5873a3f1236ec5c722c1014e36e86a900a603fa8eac0890ded465628791d48f1719242a7878b232946b61cd85590a453c762e98f1c9fdb083c7f6469ba35a1a6a216c0a90b7210b23fac50f0fe949263fd8f410fde135c753860b1f0d49065328071154d29e61ad8dfe947328e40cb8a78a46713b42738a78a44b0d248cb5219846603141174ee38c5a187477144838f56120a7d4d0a108a311447d44ee39dc60c2433452159d5229b2448c8911e511fd62d187f4a4130d741bd51ff82ce10926e7c2291b9d47d61a4868a932326441a389a2a39704e48e551f3873a39ca8eac39d0b42135c8ea4fc589ae3f128f5c45b073a135423d51d5887a39ca222c445082a03142f44f458b3613441ce83ef0f62110c7a244c98c9e13228e8c359248147362df868a9c73153471c51c181c24536093914ca36f1104274850887bb0f74100856ca17f0d4c85f51af80e22a328d1c48d0951466618b9252a3031dac7ed4fa98b9613cc3424a7b87e629ea741c6431d0614c27a3ca5b00e22a7273ac5c10b8626c272cc1a5152d350621e83ed1f5d2a8e9268530953f14c42218e18952f1ec48579014951f0f6c1e24a878866350253dc5cb1f51267e26e867e8af329ec2bc899f150e2a5c5478f8b0f561e8c54f4a978af2267c5438a9709f62a8c777880315431ac454fc43d09d23d1a54bc57907da10f44cf8a8709d22a7c2678faf0a122a5c3d385af0c761e143d991f515412a7e2bc899f150e10f4274840509ae398472c8e750f1929c6275864d1e3515e653885791546277634f8f608af34604538857909a249445474579933e2a1c22c87a30f0216d44ee8475072a137c2bc8a8f09c6142421d842507d6094453d879d0882200c54f8eef15461a742548e648af3137c2da899f150e48541fd8aa3084a13ac2bc49dd8c72054c4ee437186e244f28c0ce77133e2a1c7778a7a8227044c18d8300a2fb190c342499f9ff62a8c5508a7b133e13b432186850ffa3c0c47290a1151d45d673b8f1aa1bb0a3c31c87daa0db193c2aec4e70ab9267e8368a9f0b7e170c5518fcf133d41b62dd906d133e173455184fd0d423c52836cfcf1546172c53d46e98dd21c4c83650c780fe02ba7b5d0a113f11fce3f98f6a9f4719c47c584611f45) (ReplayFast.packedGroup 6 0x88c2ee827084e71b9c1398c4398863c9a139c02f1816010c1398ba9024231dc79e86b91e8641667ab8c7a9e8741647a150cb81862f5282cc3e518f93d5e0658bd49e8731f460582731752048463b802f00861b9c79e86b9026e416406f8121021e0ba463383731e86308279ec5190a360f2478c8c4519060f3c1e1c3c318f13c6628b85191e313a0605d90c684e709cc6338e8106e63082740cf431816078c6058043005e145c28c8e810d720f2460082cd19053c6616690da84e7302c78c8c0b0e4a3cf461081e31eae31ec06682732137145c28c85dd0bc6158c6414f57990a302c79e8c2103c6010c01785191d46320c6008e810d723d0e0648bd49e7b0de46424f19990a091c1bc8c209d03049c5ea4c7783c6079c6108b7319052a3e23f85190a36120463e8a8f18f1310e17b82db17722ea260cc0430082302c17b8ba898030f2479e83cf06070c0c63c4bd78c4e1864169904496e7145c28c85f119092da61e48c4321b52cae09380fe92f31c9c111809e89f3146428e8243049a0774605426d8256032427c826c923b02f40648b68850f162c2c2828712f224742fc49798b0a3d0c78c81fb12f1153e2a7854d004d2bee0648192954b06944a347418b16164c13dc0470096098a12ec6190b0a19ec19f825d16562dcc28b851904f61a8c2b187412136289e62082e1182d09ee28e833f0a2e06ec12e8b2b16e609ec28c86a30ac61d0462082e1182e422c552425d96e609ec313861904ba0cfc49e872721962f5c1688afb144e0cec4ea4afb84f6145c52d8b730c4e18641688c7684bb300457d8b2b06862dcc13d858b0b26146419f86a3127a29943a08c2d04ce264c12e8ea11549300657d85170a32300257dc27b16560d0c28c851d15f6077460c899295f72cac1a1827b0b16164c2c2825d1fde17e457d4c779eae2752595d0cb16e6189c28b85190a3a186419f86a30e82158c63b8e81036e2cac16950cb8c32161433d4afb84f61464530851714b62bec533508b8a3214740fb81d8a00300dc28e851b012603b40154ffd830203da7f7c5190a3a07ec0ec4fc5817a02bc7c7c6cf1e2f1be40c94c7796e631da740cb730a2e161428c851d0c320cfc33d86a30376158c3a08c7798ea0ddc5524c31973e2ec429a8baa97af164c313837706612dce5b98e5d0e812dce3138bd70b260dd4198858b06f209ec793825d1d02305c6308c2d18ea091c4d28993107a0c9c1748bc516e62ec260ccc19186231da5ebce811cba1d046544b339f1e2f5a3a0c7410a2e14640138f1716653e7e64e83d519190e9e28b851b074d3e3e5e4853517c13cf61e98c7c9e772fc47d88c0a9e4f146428e90d49ddf146428d83c29d6732a4642852117fd11a62348be08aa32cb42a88a18829f164c313814e9d5b145c28c83e71f3d30c61238c309d03146413d82070a2e158c2b48079058a0c8273eca3515b601c453b427b84f6397630c8e6e9c9b401c92290989b3b0fa46214cf78c6a4922622c20712f1310e10292608e4f145c28e8726986f2f2c1138bd096f32d3c625840918a52cde11e81b6966b07ec0eb4b3183ee3c22552c5850b2608e45528c2c964307ac0f78be6850f146428e828704fa075a552c6190c4e0b446208bfd18c20ae411389348607146428d848f0789053e0a783368603187c31385190a3a0c043e6830288d344045e3427b84f61d0459085170a3a11a41588aa518820cfc0dd8bfd05723182234c5170a32158c6308b2104f6189c28b851d0c320cfc23482d305a206dc595c07b224a3272234c33f0a2e14645078a15126a286c2cd85bd0c5e191423487ef1d4d2c8613d85170b0a146430c831721da158c3a08bfd16420cfc49a8c610cf6089c1bc8c2c9643146428b856304f61d0418b90ed17fa164c2c2861920123184813833f0cf61a041ba837902ca31d46168bc5044e0c9c4a34b0f8c4e18641694ad7857a2fda50bcbff188a0af45cb491d83f63c2248cc5190a3645523a0c5190e811ed62718b188e831d042aa854d16691d0628b851923522cba393c1fd036d15460d2897a86272f545a98bc10186049c79d427b8a2e2cb428c8b3305b6164c2c2851d20122a9c552827b06260c6418b87b50372285a189c517165a246448e851916661c9c61b8bd1183e31840f9812b0192153c2a883128e4f1c9c50c833b067e25ea393c517165a146459987270a9e009a393c6270c320b4c158858517c23104616812b03de032475687410e4e09d41158b5d14c705a4340427b954a145c5968519166609ec56b837714c52bee2a790a484f7164c8048aa70a2e2cb428c8b330c4e147430c827b04ee06dc4bd87b505a2286419d8f5695af164c8048aa70a2e2cb428c8b330c3e189c28e833f12f61ed487482fe8f6b0c2418b8027143218bc2a7833b05221ed2552c5170a32158a079c0f316f1298e013854f1951285e11c897a938f0aec15e8d988abf157c950497987ce498248bc0c3122b049c0c9491387ca12ca45ec3e51e4d0d960a5836486cf141c72b436586ca0a9408d836700d2004445e49118c86139c268863109063a0245ec0b703111f0e1548eb28f2333bc21b8e448e933974726843319ed1c8e2e5917c8baf175c32b87148e3b0a7c85f469b89d6139c581446d8c8a422a1fec91f12364a1a19cc8bf117a00aa128c33904a213841fe835308d9))) (q (q (ReplayFast.packedGroup 6 0x25e4061802d001a011483486c9005a1ae436d85170a3a146c87b83ab00f6101405087e50012088c07f81b715ad302e4bc80c3005a2e2c0068b390a2e146c1d583d7080a05945e1808101421b246059069190d302e0f98c3e8d6f081c35b4c01968a444c5a54bc18aaa154c47b4271809209c259cc00d16722f025f8c0c901862d225eac123175d2f0664b8978975301140218c0c8e531ca40064b8b825630fa5a9c1df1e123d523a9c0cb0ea5109628c90f1084a2d4a5b9c5ef08a52dbe1038eb896a7146488490f09637166c58d49f3824227ca4e7c147139d2ce61ef90f68daf1c5c36b4b2b8a2e14642f98f38951f0bdc7934979801a3b3c5ee47418a2e146c8a9447b88b211ea394c5170a360eaa27cd04d013d00360068c7c8787012402684a281cb01940339260801b0f0c072848d17520034059c5850c321a02006c00d171605945e080b317a90f0e072800d171600dc2c885930b0a18641e1804901d605e40c18ef514c6026a1e1cba909f20f0c5e044f981ca00345c580370c3e189c0768129029205fc77a8b6f18ce012c7b68741181613e4174882a8dab011c7fa453b8246039c882450d8dca3c5a1e1cbd5016631fc0068b8b0a0e31ec1818c7c8167048c0068b8b02d2312c5a980c301663b0489443138bea41c2181c1351ff109c60758ef484df17bc2b140e581ca00345c58c7d034f0f948924129808e4002087c5190a3614ea072cc7b190214145ea40b3844608b41158bf10e4e3082006c00d016630ec07c81ef03d630845eb8bf0801b03940598c3b025200345d480df078603fc82c80df008231ec0598c3b025200bc28c851b0db21b7c37286bf0792436c1e68c79078a11fc08782db05ce3fbc605400d81ca31ec0598c3b025200bc024827106061b7c7ab831316de00fc35c870704de2fc415e908d01fe2f0406e800d034e143436a8b528a1b147428d8035249909be0728c7b1eae09c4059831316de03e4313861905a602cc07c8bd7184200fc61d8129005e145c28e82d921f606ec6058c83044609ba189c3030dbe01240598c3b025214345f8803901e62f04070831301fd143618186df0a1a30840728c7b1eae09c402480b3187604a401782bd211a03fc5e08003001a03cc35c80350e0e2d4c11481a68a1b02cc61d80f917ae2fc4846817517810c0e072905906050c560fb82571e110c0e0728c7b04e202cc61d8129005e1afc0228c7906060f6c63e4303805e039463d8271016630ec09486bf008a3bbc63c427187920f341818c7c81cb2f540728bc101c202cc61d8271056203e4313861905aa04a407f86db0df62f5c18a427181ca2f0407080b3187604a41e180ff0db61bec5ea8271062b2bec6104271816603e45eb80e51782038461d8129078603fc37087430dbe1c2c138851920f20c5416d8b73211632146418f3b0bea10962aa9106878702cc61d83138576312a072cbd5016630ec09480f901ca032406180bd18422d4c5b78bd7006a011c0be80f30eaa32045d48a8f13e503960598c3b025203940c942718a2e14640ef81f303de320c61085f307ce159a072c0b318762ce428686fd04e22fc418982b101c90c4e0598c3b01f22f5c61081ef025200bc28b85190a3a146c87d81b9190601ec83483c281cb02cc61d80f90a1a2ce41388bf117ae30840f786fd0e7e1bec36d8129005e03fc18a83110006037c07280e30c9218c435e8ba90fb63004139c7e90cc909c637e873f0df61c1c36d8129005e07ac15e80ff062a0c44001800d01ca038c32486310d7a069c0d587010b461ebc8d640b38a3202cc1388c2117aa049c57d86fd04e6320c7518c8484e709c461081f117aa03240938425005e3cf435e4271862609cc36d85170a3a09c45a98035011a3f2c5f88c4b057e2f5409380ff01ba037c77a8049175109c61398f31219609c45b7807f013e088c39386d517e109c6865827104e61ca45f88bd5024e416c36ac22d189510960218c191e4e302a189cbc101c209cc36d8bd5024e03fc138c2b121da2fc415f8c4a816703e401786250c4e147428d8c7b04e202cc605804320b2109461081e317aa049c4bc8c67165609245b7804718860c4c01a808b1ffa00aa189cc430166302c2128c2103c6010c138802f16a61b541894c43884a30840598c0b005e010c82c81e317aa049c63d827112f2319c595824902f62dba595cc7b213609c47cb497983c6010c123909b1f2d1b5628b851d044608a48218bf0884b2f5436a8b6f084a2d4c03f82730166302c82c804304e231ec798802f024e25e45f8915d03c21af4369843d0161109628e85171f962fc40598c0b04e61c1c36d8c4b057e3f7c1118425011a2caa212c5910b0a0354212816716572f045ea80e116551b5613990590db6011c3948bf117aa049c36a803501163bd406e8c4b12330afc07f46d58166302c139870720b21ca45f88b530daa312a394c047040609cc79885170a3a00e487681b71f960ac41118b5320b6449c0908bc101e62ea236ac22d1fbd02ce1388c7b03f23c2405980cd0182308412b8b6e84e30f2478c40b381663c9c17b8ba90242306416d802f0d7e1bac5dc40b383f23c2412185170a3a310c37686eb0e521b541388c2104ae2dbc86380b316a610cc7e58c7917e224640f68c8284e307e478482430a2e146428e81e903e22fc464181b70ac6) (ReplayFast.packedGroup 6 0x4302028c63d053a4312027c2130b6e44ba003c04b009218a43108306800b011c02484e106da0642001c04f000e0014001800100a20afc029905681ef095c5d9853f012903ce15e8d1881bb194c82e40c78b4242b202ac0591736031c2c2861914c6031c02c800d00aa059c0808b7a80ab0374063803500b2015405c800d072a189431385170a3a03dc0798b7b16c6037c06080bf17b22f2c1f28fcb074e080c5e3846917922f4415f80ff20a23ec2080c47317bd03ce01a851d0a361b52063c0c701bb01645ee40c781ba031c1f280dd018a016405c8bcb08a617d45f140c7818e01645ec40dd9686016602c800d018602f413780dd22362cec1d3831516ba2d1c30f8b55070e14d40798b3f02522d04073810103020edc37790fe830311fc1818b588203037406180f3167e446c05e8b3b04de0c545a383a716ba187c5aa85350202011c05c86270a32186459e8b5907ca3c945eb8b4b05aa0c045a282bd05ce2742094c00d0c3e2d541c3812902fa2cf45ad8481021f456c3eb40f381860374137911b074e2d7405e8b3b062a2d1c30f8b550a6a040402380f3021d040600685170a3200e408088f4821f0374061826f017a2cec18a8b4722360e9c5ae861f16aa14d42c986270a322d045a783370af20c9c0c08b50820314845a240dd84de032c02a80b9001a0e5428b85190a3a186401a8fcb021e1d4c5fa804701160c546298ef5181e03740d48521191e0ed41eb810104e2060412c8b8f18da1b8415f8743223e060c61e85a719350f5e28e85171f962fd400683950b2216148738b8f1fbe088c8ff80aa8203032c087826f001a147428b8fcb17ea06a42908c8f040a1d4c023803501163bd405c86250c4e03dc080816900fa0fa464b43b58196043c28e826f0a2e3f2c5fa8753062a303c023803501163bd406e80550e0a1c2c36f8259175a41d41da82e718da0dcc61e425998a600d41eb41a98196147413785171f96043c5fa8753062a303c023803501163bd406e8c5300aa096463681a90e0a1c2c36f83b5175a0f5e1388919171d0ed602a82e920e906a60ca8057017218640d482231f7602aa12cc26f06e6043c065826f0ea60c546078c530a3a145c7e58bf500aa015c31385190c3230f416882b914123ec4383873d0622447c0e38c6d04b22612087c0bd021e2dd405e810f0c3e2dc4006826f074e2ddc28e85171f962d942908035017214641f283b516c2080c5b3853511ee3c941808b6b05ce29521dac3e5001a02f4087861f16e20e1c13783a716ee147428b8fcb16ca148401a80b9009204c4792807d16d607dc5b38535039a1d8c83f840521dd07360ca805900ae1c5c38687a1039a3ec4185855a8407012c8458f250601043e0878047006a022c0a38ef4821f011c01a808b1dea09bc18a83a70a3a145c7e580510172189c28c8203016e090c12c8f5307ae187c1da810f17ca2ed45f98bef0a6a15e41938bec876b037400685910c4a189c28c8b9901ee2e745cf8bab186205a40ca838720ee15e426583b50e21187e28c851b22e1043e00683d70a42022c05c80b704de011c01a8ef5062a187c31286270a2e146430c8271030604648f68ff3021e097435c8b9316fe1b145c646b98116187c05c80b71fe6097431386190c4a47b40068521008e00d477a80dd062a145c28c86b9057e31746038c4f0d8b2b7c29a8b128d73015402b851701fe1b6436f86f10e163ec40d58bb7182a002c56f814087af09bc04580b9016e09641218203008e00d477a80dd062a0e9c28e85171f96015402b8bb1182e2ff463a8271172a32a41eb80ff0db21c3c89c8379144d0f5e5ca851d0a2e3f2c5fe82bf18c10ed600680330a2e14640ca85210d4e04f458943a787ce2caa101c08b0172080c05b434d870e0ed2101c51d04de145c7e5808b008e00d477a80dd0c4a189c08480f702d20e9c18a80570486096410186ed069a1c5c5db8bb507ae44e2101c0dd04de0c5402380550172042c35c82e905ce30e41018133117a31c235ccc0905c6300c608820322610d3613782590486011c18a851d0a2e3f2c02b86ed0dce1c5c379834d07ae3024603832709a2050a1ebc51d0a2e3f2c01a805701720ba41738bef187206541018ead0266072c03e8c7507b214d4634434d8eb21c5c1eb834d17de44e460443d7980e44e45f643a784de0c5402a805701722fe46098195016e090c12c8c7305d207260e4810a84df032406580b90c4a189c48e8bf11846011c04580351dea09bc08483a71852059c0b480f6874f03240658c23001a309c1f28473224a2e02137cba1030630ac2818c2718520f948bf41ed83be07c40f683a68147145c28c826e801b0034767800d0e82003459c85170a36445c0518c9d03da2b5c0ef81f1074e0de465043a78b26145c2c2851d166e2f9a051c00d0a2e0f5c6058b5912f2003459c83a7193632340658f9f190e1ca420290f701462f0c1209143175e1b14367876f03062dd2051c00d16720e9c7cf8c0b16b22b5c1848c01151e1ca42028979191a032c28b851d00f605945c386b91e62028c11181b717ee08b462b4c0d819e09dc8204c01805e00c40168c0116792a3e5d48a8f21f9302e0068b390a2e146c88b4ad7801a2ce456b85170a360eac2118b5895af25e45c5800d16720e9c7cf8517193a302c5c88c3f15ae0f5c6434ad783e6)) (q (ReplayFast.packedGroup 6 0xd401c86a31cde491c30e84cf0d722114362884106960d4c66346c58b4e173473f813906ca42fc42587cb10991ae62ad82c510ae1a8c21385a7006a00e41a48197198e0d64420460b8522411a2adc06b00de1a8c2598e1686bf18bc01c835f1afe14843334427806a00e43ea881f0c86013c287860b101e169c16288090b52173433786a3248e133c4cf88150d723d7c2ad84268d731ffc40a845b1f7d182e2d382c5069218940278809103e143c31782910c8648a43fe9275234220522d3c60b0b4d194e01b8039256239a41bc82ce8c1718f40028037007201444828829105a065c41d45a7800a169c41c86a30c15189601a80390fa9182e0028053106e01ac01d806f1ec220c4259839d1c81169e0028827000a014c41b859b0b7e177431b8037006a00e4036806f0c16201c11b8265107615b42d386430aaa42dc079c2b901e5182e0028053106e06942d3c00500a620dc2cd85dd0c6e143c3378037007200ec036806f107615b43218555211e14946828da30f5e11c4854455b86ca204a29fc037006a052c0b54427800a201c343880c86df085c897421b8c7a3d720dec28f042506a67a788728303046c17e404f80a6205a00bc0350076204440d842708761d5a009c79d24ad00160028017009e204401b803509be05ca002c017000a014c47e81a9109e2264009836310fa0cec02988fd00d601b403784b31c2e1a8c2b688f91c2a154c0c0401380a606a4427801300d601a4036806f10ce0dbc185821b06a206f446f82b788b624420d4cfe700a20dba002c0130d0614fc002855b09c20adc423918d03510ade31780130c86168c0298037006a00e4036806f058a0b3c15b856d061216fc2aa908f216e089c1148cc28ab714fc002801300d600e403784b315460adc2ad88530d4636a215bc2c51fce01444358071110500160d282b100d601b4002832100d600dc01c806f0966340c6cb82bb1b1900160d2853f002601ac034803900da01bc002835706c62a8c2d3888306760ada2d3c6a31e09156e0d2801300d600d403784b31546214c351827d19a208a46f2453f914a054c42b81a502a6215c29f833b11123eec30e8fb88a7f01ac01c806f056f12cc6cb4017802601a401b8035007200ec0378405056e005c1ce804f0a7e207c436855b1fce0b144448027059e0d1c2d38455088633241168da08b4f00d401c803b1b2637f465e83731b9d156e1ce806b006e00e401d806d0642169c42b453f809e0e7415b806b006e00e401d806d0a7e2034038880f1fce0c84404830b1a1a362415f8dea8a7f0e7415b801300d600dc01c803b00da14fc2ad83211082169e0d28d8919fe0aec6c9455b873a014c01a803b00da01bc162856d0ab621aa29fc39d00a6004c01a803b00da01bc038853f1fce0b14441856d0ab716fc2aa85a68a7f01c41ce82b700a6004c0358035007601b403783210ab621141a88f990c3a39bc2b688530a7e16fc2d3d1c3199608ac701455b807200ec185855a802f0adc029801300d601a4036806f11fa0dbc1a88f990c3a39bc00b88f911be159e26b84e7153d156e0d28d8886bf00d401c803b1b1232ec1148dc8856f01b4035806900de0014029801306be01442ad804f06c6169c3d8879d100614c415b88f90a471a8c89042b780da01ac034806f000a1ec43cc87850f363d0422d86310026190c337850f073a168454b8f950a4647ac3ee854b056e159a2d3c053007200ec42688dd102a21ec1ce81a50676364a2b3d06710a1156e02988fd10ae23ac54b81a5009e207a1afc4dd06bd14fe427855510a514be01a803b19a6390c2048e5e8a373a2c74c872289eb13b446044a18c163c6a1ebc4e70a610f1627687228427143c79a4017843639c2009c01700da01ac034806f1e42004c109800500a2216c1af804f1046014c7b084dd120222ac72c88f086bf00dc01a8172802f004c035806f09663c844468213002e00dc01a803900a2365c6608d17009e216c41182bd045237bc1bc8dd0802f0144027885b0676208a009cf210d3e3c34035801700de12cc00983c508fe0f041af807110c20f5c6b5886886bf01bc00b847f078221d41af8dff10fe0f5e1d98e48878b0f147c08878878b3c3403883d680273c34436806b00d2004c00b806d00de0d7c74b8dff0cb23a6c48583c5023a235446083b31b7a34ec1748e22889f0ecc0ae43d79f9e21921dac22d10110dbe1818071066f014c43e430380a6219a12cc6450aa63a9a0c0c06d00de152c2aa906711ea060444e421390de2484038888c840718d47c341a990b6139c4264181807200ec2d88212800b001427084b30cc2046c25092230c52478a002c00500fa060412c84e106de06a445584f5111d06a6002807d03020964270836f0352080c27084f5231a22d212cc4e106de096444a426fa00e0cec7ac425989c206a48c688ca8303001403e8053030106a612c84f10351096613788d8842715ac2974181830213841b7800500fa084c12c88cb04df13cc458418189c20dbc002807d0302084c33782591162233c46883ed073a16841378f5b10260c0c8ed87af1f2a2352181c209041a1fe443c426f91a2233c45884050076113c2b388d3087e38e212cc4e106de001403e84eb04272364101c4e9118906a627788c48303005c8c841298cc218f414e91dc82030e7452e40538c76) (ReplayFast.packedGroup 6 0x183605e87bc8abf17442af460b853a497a303c5bf1ce9180631e8fd08bcf18f484a45df8c7a4222168c63d05a10b5e31e82d68ba7186430d86170121117631a91de832b065422e452b8c8a14aa0a8c5b102a1169e319860c85a718f416945658c5e40d22adc6372205150e31990a28a7f19c42ef452f8c5e423a294cb89001913d634f89fa8987037c07f44b98c7a14a223ec409037111de13b9208887f197438a442780c6013402480670c2e186c93f43f989ae0e7471b43b58c2e186c251436f90c6391c4194365825619a21afc7b1215e1fea19bcf8b1efe159216ac63d05a90c4e31e8ec2855f116c32785bf068e468430a90b30ffa3b5434684b9065d07e60fc82c703420abc78981d4860707fc165860120510a8e01680bb0d55096609a914683af198408d84a2838b190c3258b1c837f0f9418941b98186450a079c647217101be2e087c10ef610fc935406d88863e2c271879480d700141fc8f1080d318f415182d680a711f43038476807716dc01cc237047a066c0dc403786ea3f0a01ac2e31771005e2c1858f047d00562198e4e802333e4719824d1b8900160798017000a18f486290050c460712002c00501e6014c035803b00de213c2598e41073a3d84423400581e6005c029800500d601a40088015007200ec036806f056200dc01a8d9b1c0a0af46f98321242e0d6c2b68dff1c02387c0eb85211b6e02dc41b824d19d100d601b82b101e6005c029800500d601a401a8011002a00e4036806f037e0afc1908cb30cb6485c1ad856d1bfe1a546cf8dab03ae160c2c78d7d225e02dc0f3828b19be3614125807f084e42ea01bc2b101e6005c029806b006e00d401c803b00da01bc68e8d071956346c11681bf0642196c90b835b0ada1a5469285830b1e14848978816849f196c1ad86948437122c25541c58b062b9a0dfc6d50d89057e6ea8cb9045a3612079c69f002d01463238fa2802f014c00b890102be248431786a3123615542cd8005107a170c036806f0ada00dc028885b037e208c734826506f2179c3e987650a4a03cc6f882bf1a2106fe0028069007201b41118267034a0a2c6c1405180a6005c480815f124218bc351891b0aaa166c002883d0b8600dc01c8653059e0144411830910de099c32490b682bf005c0af8f611155057e00b81bf10b624840298901007200ec20281c51236189441181a502be36920e2c40500a601a4036806f0bba15542b684550a5d06fe00b892100a62404034806d00de0b14177856d08aa246c45585550a5d06a62008ecb214105c62d485d30bf1057e00b839d1155013e1f98ed72141005e02981a90b4e173400b804f0b6e39a4897802711fa099410b859b11120d240af890b0a9a420c787415f809e005c0e288570b6e44bc10b88890522169c1a4805311fa18dc28781a9004e166c2c782091cd209942e6866f02be3b9c40087ff1fd21f7432e845911a9057e02780170b6e44bc10b88890b4e0d2402988fd0352009c2cd858f041239a413285cd0c823fa440084f52399013e00b881f0b4e06a4027801704ce009a027c1c5002e215c00b881f0352005c0278069000a01b41458039034a360419d853f1111013e02988fc802f071402981a90b4e00140358069006a00e4036801705b60c84027828b02be23e440b884f04ce0c2c6e38d7f045a32d20afc1a90b4e18bc0af817104ce4564404417180da01ac16d8321006a00e4429881b034a0c2c6c3822b195d057e03481a9000a01b414585a70d0e1ffc3d9806b05b60c841a58643232e214c40d830b06bd013e00b81970b4e0d2c0e285b71cd244bc132821702e2465c19b4017837e005c2db836e802f005c0df806d035201bc029856d0c8607142d385cd000a01a4145804f02be3bcc181415f806a00e4317859b0aaa360c85b8cb71ba60ae41da404f8352013a00bc1bf0352005c027cef310d5005e1328e69037e06a42d385cd04ce013c406850f0b3615548048e7f041204e41b2815f102620543e584c30fc60fbc26787cf002d06fe03681a900de014c2b68643038a169c01b803902e206fc13282671cd2013c40788090c5e15541a4860b23360ae415d8d0482e3190c02981a90b4e00dc01a88f91106214c287862f06920a4491487fd1d261fdc09c91a102e2137447141bf80da06a403780530ada07142d385cd043616dc89782090b1e156c18183370692438440087ff1d8a1ecc12781bf04b223d432f85428ab701b40d4806f00a615b432185a70b9a00dc317859b0aaa465c2f390b706921f4c422876501e6149210dc1a90b4e0014034806d0516086c0279225101d086e03681a900de014c2b685a704360cdc42783491fc9086e01c8555232e360c1a481a5108907160d485a70b9a00dc01c865300a2086c1678309038a190c2ad886b06062034317859b0aaa099c85b455b8352169c1a581971106203c92c8336838b00dc10d80510ca6169c2e68035103e21b4444820b038a1f7a213c03500723dea0d4c427007200ec2ad86b906761a8c36f86d9066e0afc7b081a88dbf109c2ad86b9058a169c0358035007201b435186d50d8a0c8416d834f1cfe331c36c82bf196635440938ebf0df21b945dc8d2b05ee35f4126817519bd1b6601b80350072341c1168caa8dab00dc01c82b90576341a362c0370072364415f8d128d73156c16285a7084e))))) (q (q (q (ReplayFast.packedGroup 6 0xe8a0acc58307b9055e0e8815902ae1e3c1108a5306a605640e88fe70f1e08844c982c5053e3f0c1998747127a04e4267815314ca28d41c682a484430d3c73f8317099a1d1a0e8c15903a21e3c77989d482b307443c781590ef2286a0acc7790c920d4c0ac821f05b607440ab878f140e19c4817845b055a283c3818fb906623b744c4822110121e2c50c8a150d4639bc30b876f095213fc409470382ae1e3c0e88a070ce218741468e6f1cf62862156c1570f1e07443818a0682b30ab40ac83329013155485c859b1cf61fbc14687c11f86202449a470389a2116c39b87991ed500de14f8f9d006e13360b28600881f18c433443fd8c5e1d943d985250cce068c18482d083a30d4c0e843e3881e3da21c6ca65088628d2152c3ef104907460e8878f22d6133c31d8e6f0b5e055c26f82a51de61e7c158821f233e46e400f8395071a0ac422d83ef072a40bc90084750f0e1e043df87ab098204e4789879714822bfc57e89b10a722be21c6c2b1205e28d456d830b0c92116c81f42a5843e0ac412e8b2516462b1c2ce84430a562c7c1fe9167054a197c8cf83e307190ff647982b10f3e052c7908796842f170c3e241d18f1e055c10b8b191ea213340e8421783a20ff4266878f042e2b6a36fc09d04ca2c3210bc78f02ae2c941f785b7042e13547be879b237a04e419543fd8a1e07448b381570f1e0ff4266882d0e062b1c56c867108b6155436f47038c920a3c31b850f0b6e085c4188b230ce20fbc269845b1efa1c0a418c5a10c920c2c2aa91830a5e110c3f781a30f82480c77c482d94a6299451a845b09a247f2266c4df1d8e3d841bb916887fb085c3519247050a40940b38b0c83a3055c3c783fd03a2133458c81a50f1e055c58c84df158e40543db877708022bba266c3fd0f1e133426f8f50899b18dc28784cd0ce2116c416830b0c92499a416c3fd099e18dc0e881a50f1e20a426f8ada9053116c1b148278eee102a266c45b03a20ff43c78ef314b6069431c84cf06c6137c51a4363873a3e1480a41d187fa1e3c4be878f12e2143c0ab8969099e133449e90091cfe0d8c10481391256116c26f89530b420fbc41385c912ee074424244cd8f1e25c4324828f02ae1e3c4b4867108b6133426f8952904f19c48d548258b3e19c410585c304ce17a43e88f03255a39e21fec14b06a6241a0abc78f07fa0ac40ab8753246e13748c792752046019c0328063104a3dbc481891f124621c42b68321034a15541858d8e9047153c848908487fb0ff43c781570ea6406442e43fd90461e3c35183fc90471e3c41189230ea5208e3c7882323ae1d4c8c7890290471e3c91088af0ea5207e8df88009037135c54f4817843a2922109c29104252056091819290273cdc73348118c6a18e450645c58b8a16fc7f840f1899603c4083480f8c86139c342451b89da146a406c4dd1f8d0d9606586690cca0d947de45778b82110440645738aee15cc927470781ce0502359c41309ce3eca346c41309ce48ba344c4e708261a24345879d201d072614e82d0801700bc09380c90d5500260f186e90da602bc004800b039119fe1a4901a8ac3193c209879d09ce19bc268845b097615dc2bd868d21ba1ff2209c4e71006404c8e68413004d157e1ec917688271a8c20985a90cfd104e27388030d161734359880f20261c1c3a682c50d46104c2b08a132132157a209c80f09ce200c80986890d161a8c32084df2242104a407c80309ce404c8e680268ee30d641be44138b9a104c4d48485137d158627387070d661582383c5c524e115862bc89c506c6297a2afce8f0b5219ec52f8975138a18f41ab9192843b138410e835b0d3e44f210ec4e509ce2be40e8c21d09ca139c2708ae50236232432f824306b249bc2b08afd0ba2157c0e8870700fa064406985fd8b521a8c2fe45618486158455a916106b2046c937929b0322033c26f91788ac3090c30383591de62a0410785dd080a112c2ce844307de134c3388aff10221e6c2b08e790f8a1f443b885e50816155440745618c1e31ac2b08c50902316743ba87c10ae2102c2f2880f861a2bd22b0c327098113e68a0807f09f109be133826e811f023c05541d183a215847a443bf82261c1a10ec4e509ce2be427284e715ca23244d880b586da046c73581d30bb240441df82a9016a0872406c509240a1792404c26722c9201e33890b48ff73af48da47f9806600bc02947e3806200cc31b85268fab42ac52e47cb88b647923e1c2c31eca08ca3bcc29f1d5110e632883b30b8e13bc1f984610ef210e2002c005139d09c600282708f43001445e414f800a053a3cbc0051f550e8e00283a28ef700143e1476f800a484a3acc00523651d4e002928685530014154415b800a056a3a1c0051e491d0600287968e7b00145df4729800a421a388c0051ef11c3e0028f748e1700147bb4283800a0a0a383c0051e0d1c160028ea480570014015407d800a01f2377c22b044e32c2376ccc50452366a370c99106960d2451246dfa21e150c3f346d982960dac6b046d5800a0f9477d41b180f6107489681b107591b162d1928a8d7319c47db40f7862a03da0cac043032901b6269806c84df0834137438f8b1a0e3a34ec63523d5156e19d855a89870484261465381c22ef21a6c3cb0699189631e8904800708b4001461583c244e20b8c69d02e1) (q (ReplayFast.packedGroup 6 0x248603c904a923b357c2838e0880570854015436786ce35e248dc91b1ae9140628185011ad9246e2838e5290cf02f443349198a06357a488ca6d032e28b221ecad9087a2bf2485c1f103d2078c6bd4839907234241248cd6920f0d4c0c6490589a2135c56247d589ce13443ea436d82360db417e47d588b61f52480c3e522ed23f600683d30796322247cc45b1d99192e337864b1f4a3b8247ac4830f4523c614a8291139923ae2e5919491c706a403b4241801a0e5486d8be1191e2d741208bb091c3110c2208ab491bb3abc74048d9879a043a46ac38707960eda469c1b91e6220c2468c5051bbd1436073850c919f039c87f44cd89a213320fcc67123f103be07781f8854700fc15141e183c2413a432c1ef10c920ee093883a9197170c7f444458b3a1112462c62f1cf51dbe32e876e8eb319743ac48c189fa3c5245ec189091a063a45ac4371bb122c637c89148e0f02143834525a12214923dac6e10f6a2aa41a28a668f6b1b844e4466b9e5e13ac3da45978cd6165a455c197149522961bb865b050521360178f668f2342042f447498b36167c03b4597a22a2b32218c4310f221d2220dc41b02e5066e0cd8596802b005472f40cd909a033244ccced1bba02fc44c489d83de3c8a117c20d045d226669f8df91b8233b4004c125001122560759294911f191c3248645148d00261738008911b16142c9823e911316142c9823c8fb7161c7ea466d8b0648ea139c6330fb609ca335c5550aa62b221e3c3db078d180e33586030cd9220e2878511165121fe2cd862f217a42e243ecc8f17ea0fc45ab487b888227da43cc02f10e7049c79142b9857221cc68a82bd1b290ae643982bb0572340243ac87504ce01dc2aa893290eb26142aa898690e7362c68782bf1bd921be22089e490db15544ba486b801a08dc5a48c1f185a0fc45f342e185c237d469b82e71b710b864358d3105c234b2435c2e305d236ca0cacd6719b6349c6ad8d451aba35bc6a78d691aa6021407382b90a420e1c0ca486985c614ea433c08510792136064884c819b0334426450d8a1a43fa423c1231e66064a066c0cd108d21960f581f31b0521860198f2290bb012c0fb807c90b711fc5e9485788861104449484b8bba212a427c0cb109d214e89d80aa90a306bc18e82ce909f02f4677484d9db23364671484b8a5a15549594841824e2102423c0bf19b506860d08ea105ad211672a85071cc50ebe093913e825f04bc17b811c845308a41d74841824234a241ecf8f016120ee0918cfa80033cc4000809e9073091c1258cd4906f1bec57d48318df6245a416c6e5095611fc3eb44b1826212c2412c4e709da28e45764819868e0d244c5481388fe12a2214c5850b2210a217cc2f909211e5e31e82c90c551c5611a80d4866b0cd438a81f103c636d238ac3351b5a079c6e5433583ca07cc0f78dae85eb0bd49324305860a02aa102c61306a618ec73785af043e052c73f8335040a4692296c0270886110455942059d1a0dec8c382050a590cd619983350f2e188c2c787148f2f3c4c743879690131554726400984920022376cab121422b0a21acce508663762218c749086a10c4675415f82be3dec3764217841e085a3eac5731fed1f4634985788e6b188c30e869f0e6a1a52230c4611f363ba2186c59d0f821dd4205830d0bc901ae313806a8f8f1a7c74b47a18ce2110c1f785e90fa23c0c4708e78836b011c3d0419b833606d23dfc02f22311e2e06b83df22910f9e1f38b728e8f116c2f5c6310bd51c769558e990789076653884eb1c3106860d081d88e07336c6a982491aa91bbe27f82a51c511ae635c84e709d6257235cc96909c62582359ca8b09c62a5232dc04900960bf232cc7a30a150a3e147864f1fed07ee02581fb00f911ee22c87c708f5195e70f90a71b350abe14a82ae8b8f06a44fc453989c23d1229bc6350991133622d86b2880310041ce87d4866f1bbc19b42638c6a18e4507425f8b12160c12f837304c5115e31a852487e308b41d7c52100ed0e8e03a807b05150e36806834f8886110453443379b2a08a465f427b8b12160c13d433189ce3d12156ce8f159d0a965728adc853f062c95380b680a70e743db878900a5088650e828f13ad07764ec828f143d01de03b894306a6077203bc1dd00ee25c41ac893b032e25ba0eec1dd00ee25c4110894f02a63eec26f89310c2e186c30e862d12de0a7c64a8962853f190c273845b09a2120c4888781061211e417f8eb7138d08864b7807712e2135c28d895683bb01dc4b8881912760774351896d12de16fc0cb89430ea6258c273880f0ffe1ff43d98f0304421ec44a7422180ee25c4327815307e224c20eec07712e224ec4b78197128608844b1845b12223aec0ee422192de24ec03b8971032e250c327871d1262255c319830b219e0f120eec30b1261076e35c879880ef1a7c0ed865900ee3a5c49341db92be076c0ee84fb12c507764ab8077124e3a5c32b896b08c2076c27085c7066e0ecc4a784390a6e10ec220854b1e3a25b203bc1dd1276076c27e84fb12be258c4ab807708ae25aa03bc1c709a201da0eec65b06b6255c6ff896b242e25b47c8915f12be258c220843883b7076c1b8893a83b725bc1d78f89124e1a4c4b581c705b625b42b185530a7237143df81db03ba3adc3f781a1221e0b4449841d187fe) (ReplayFast.packedGroup 6 0x17ca16ac5930b0a08e400683950a2e25ba002c5850c3219ec351800523460cfc28e85171fba06dc7e484a909be161430c867b2256261487a85190a2e158c47e90fd00aa059c82088990bfe25c416a43ab8c4e145c28e83ab0375001631385170a32147430c833f000a0b4c0dd87551cde158c2128c9c800b137c30c8005014739bc2254005867e328405184df12ba0dd45ee800503ff07fc2c585930a3214740b5904104c246c45a991110e2d028e2c585170a32028c2fe85628e2f1c5c006803312d924d68898379111916462fb8934875707fc1694271875600341ca85170a322de44c58c610b2e2b2a04dc5910b2609c40c1809a83c3078462e43f188120c9c49f41e1801a145c6528b5b07e22fea092c8fd03ce04945e681e1178d262e0068bed0a4231824c4cf2303cf26240f981e71805262662081e5182d2616002816a92f3444c0b4888d911a003428b8c6519522d7c1f88bfe92ef31945cb82bf17fd25c6006803312e108ae113822b168925c64b08f2285ab189c16a897092c3049c0958b8290c32184006431592c20c545d4497580b22e448e08bc292e32f64875820092df2f1c2348c3700ed1aee446800d0a2e1aea114c00d0a2e2d3c5f6822918c1031602c8bcb018a2d0a4b6c0591e4507fe00683950b0a14740ff80968bff17fc59081e917d125ae5ea8bdc92c72e2c5ee4961808a00fc5b8495d801a0f446464717970e2f7235dcbc717a22d0c1f88be08bff2c8460d45ad80ce018422a4075895201d20f0cbc917360154006803321fa1aec38b8b3303c104962d68bcd024a2e6a2d6c12302562e8a021c043007e338224cc49911290f661ec894e859b16b42ff85d1059901e603c807b064119e674e867892af107c225494f883e43ba4a1c643216219a2363c6c71529066631487110332129248cc649123124d68528a17084924a627684e715d9249e27684e71471067e59284e515fd06660cf8198923b14f459a49198c8a2982478c0d31d55064608d835903210f561ea8e5507a638d245eca1b13c2281440884c913a510a62148a8087ab0f441ea8e3e915718c43ea489986ea22f22dcc9a100e2263a2d8c5530aaa26ea100c86f13e900e62dc80388337429c10085b1033521fe09b84aa8d7306942d182328ca31ae491641179dc2045a227c651089d196624186589097212c555844315c1212e22090169083276403889cc907b083433991da907701c452641db83b63c02366c6330d991fde5518ac08fb33efc3ff45258b3614923a0c6510caa29820dec655037917662ec806a8e2b290c0388b048d8f2c940388a528d731e7440187228cff0fcc1f78a688c97083410789288c432acc0cb8a288b8b155443f458d8a22192a280c50f23e5132e0388a2a88d7116423544b991562c5a235c673052218e43ec442995fe01c45204273852209ca1ffcabd032e28aa12bc3610d3e37fa0bac35306661874737406f8b3a01ba068c69f201502fe1a98fea812b19fc74a80948127024c068817504ae02da004c0bf00110f7641d884119f90eb60178fcd0ca50eae006839508510c0e14e82d280471c5411a8023230d0bf649a906e80eb02cc03a425784ae0bf20eec8f103b904ce31785550b7e14c4741880106121f0484b837a81ab0eb41d5807b223901d606a807502de05b42809247089615bc761929c81db4184083407581aa01d41ee85011232491c8b5817301da0c0c666846b1bc2255c1158132860705cc07685011232491c8b5846b12ae0ffc181446b81da036423581070ade112a235c07908a50c0e6678919248e45ac4ab8de3045601dc268830287ff140c35c8cad0456355a1eec16301aa140492390f300ea0a944a14391857645321c7d16b20c600ea181c96512ce2a8c4b441d1819614ea099c6b91cc103c63638ffe81ab01d427f409586921fda047d241004d01d641e8367029a05b40b78e9f00ea0de41ba8133011e41040c480eb112a0c5c083408f826645ac831830320ca03c203ac14d1d3e45ac0b7816d00ea0dec047904101aa008c7e581d11d860622047c16d04ee3f1c2db90630c363b0c26581890b1a025203ac14d1d3e45ac0b7816d107a0d9c9238377011e158c1c780750156008c010907b03a2041c49391d280eb01d4796438f9f8e185c30d84cb20ca12e41c7408f907a14049238741029a06141ac818706ba0d9c1bb83431d3e45ac27088451096023c265861b0d02160c1c8895d0b890e4623586210a820f741c881d1124d023e4228e9f22d605bc48e85870b1a0ffc8308681011e185c03a83c10a8225744b0484b9d3e45ac7e386170c36132c83281f5071e1714425859709ae22622e2c94f022e17142a7880315962bc45508b0891c3238421e4961804e045c908854f1422257e19d8a9892bb158c42285970886135c7284957961a08dc8318215251d253e08b802715b211b45964845908a35da41ed2511079208e2de88229287348473084731c7920f6923844a8d1702f441e45c58b8a1a2a49dc3a320e124d61ef83d90725074616890930c52074426545f38bde17cc1c1493186360c6403e492ba3d2427a48dc9c1131a26740cb89be8ccf18bc33345018a02246a109c6730425247648e8e108a37135c28d491992323842493c07500f2041c387436786ce399248dcd731cc2141472845018a02246a48cc9191c25))) (q (ReplayFast.packedGroup 6 0xb8c0cb863109e2116432682c51cde491c30e84cf012e3aa411042e3804e0b144f785610696148c4d4423b8476009c93a8ac48477065c11d8e6f24ea187490a423b94e6228c3a98ac2837b0ecc22c864d0cde06f411d8631032e29c43ff868f0f6642e433486cd061e0fc425484eb1fb60b8c16f87dd18aa31bc19e83770ea22f6c41b8c2487e33a3c91a8ac084771164326866f114e2b143a9918f14ea2b341a382950a1e18d43ee87ff1dcd06f61d9823b09e21774326866f1e361ffc0de8acd22d6133c29681d8837b116431a850f037a1f744f782950ef229d211dc4f10c9a19bc31885310ffe1a3c3d9823b0cd20b7c3ea41d189a207421d9cabd07661a7c3c78a6b0952132c90b884b13f90ece55f8abd076628ac1ff8a6b02960d4c3bc879f02ea279c102894b157645cc55c43b3957e2af41ac8ef314d60ecc40087c115560fc41a489a70a462aec4978ab9231e483c55b43f1957e2aac2768abd07e22aec425844b125e1bbc8c78ab887e31a8c93a84ff1c610ece1e28aaa875b116c1d5c4e70cb10e9e2cd852a83b70a440ed42d585aa1e747c543878a1e155477541d18f3a1ac43c990f90a1614240e88f1e85f70bec24c43639bfe0614349433f8dae3a0210cc2190a9e270c2aa89c4843326fc2d889bc80570864015405595122a4453e80550af10bfe30e82fe80ab0ecc02a432b907615e218ac64f149902fe0a5890706a60cac05f91f6860b185c3e34301939601c44f742d58a2217242c042878c4229a213ec4b91519066e288820f0fe50006000819a84ef00043cb427580020c12138c0010ff504a6000812884db00043bd42618002487a12ec0012245024600080908483000486b422d800218aa115c4f30ca108a627984511e01089e38a8a8283ff206450f8687133507b60f0802683d30e1c1db41e78fce0d920f0cb23149e065c54841bb94722bba0a7c3170605024e0bd809280f7134403d4125817613e2077c643123103963268740818b0bcc07740b389a21d1a04dc59d0f41025e7fb85750ae501ee31a882880e707bc136405986f2229202ac4ef08c1003631a8362800b148447b40018166000403180670966000402580e500ca147428b833f036e3d5402688fd009201540318061007a019c006803312d6137c4298f230d75000e030806708a5000631385170b0a146430c80050002000c0b48165067e19ec26f87270be21aec02c81bb0bea0b4449d8ec31a65016619f81e10b0a186433d86a3001a145c138850510f9000e19f8001000a161430c889909be05a40b2814f0cf601640d386a3001a0e542c2851d0006025c03d807280b300341ca85850a3a0fc42fd80971fba4432001c51710d6315c4368c9c80032614000800502ce397428b851d1f96000c31382d701361d542128be1172a2f1402c91c08137145c28e8fcb06f21d0a001cd9d074e4432000c00d0066164c28b85851132026c11e80c507560b544358229045601dc00183d303da17f429085dd168a2df413a81270e4a00047484003845600345fe8b9516ba409c0f48003024e0e6c3df409b9132079c44c81250136059c35187550b26161411c862705a600341ca86cb084a30b46308bfd075a089c4054125913204940f3c33f0755049604d86a312ae2264006839501361b2c16a80590b26161411c800502ce00cc2c585190a3a0dd426f904103fe098488591b116a62a3c4398af6813700142c58585013604942fc87430756222406b841f22563282092c5170a3217cc2b1409b994e324c2828be2800b001411683a70c3e23f418a8241024a069c0b4816512c609742fa827d0e4e088c13b844b1662026c20281e700aa1f944308b4284fb00141168241024a05a41d386bb00b2189c16881a712c6187c47e8315001a00cc761830108d109761d3837d111a41142ef85fe824b0904002822d074e187c47e8315161e2f5c09285f50eaa10945f08c4117fa01640f58970824b0904002822d074e147428c837d0f9a079c5eb861f11fa0c540c281248483001411683a706f225e40028379045a028c1d3861f11fa0c544c283a70a2e14747e58743050e3d5438b8be28377161430c81ba845b001427086270a2e161428c8619029e0cfc33d84df0e4e17c42fb82d1082a39bc12e822d02d23b0c13883012116079c12084250bfa14a419d8a6f1536206c54c422d8c4e0b44006839516d21d5413e84250d7609c46478c4117fa2e545ae805912c207ac204822d00061f92234d08b131109f65eb8b0f0eaa16441bb800d072a2da40b3846921ea0c541d6842504fa2cc45a991a3024b01544b88124875b31845f08c4117fa2e545e2805912c207ac1d6446997ae1d5400683950a2e2f0c62b8c71064e25d423489da8bef001438585f702d224d22fbc3790b1616142fb85170a3a1d0c7e589848e8732a400683950c4e145c28c8eb305ae25dc62345918b1616142c8470b8a2e14646ce85f1194106ee1bc867a814703641f28742800b00140b4816509be22640dd8619014506ee0a785850c3219ec19f85170a3a0fc41bd85fb0376040c2ffc1870e1517ee2c2858b0bf6189c28b886b04e20b442ff822b1d8617f412043f18b0a162c2fd800d0a2e444c435827104560dd42fe8c75191e2d741f88bc49133186428b85191cde158a436c22b0bfb145c28c80770a9e21b44b945f3988a) (q (ReplayFast.packedGroup 6 0x3144f08109140a044c0358a1b00de200409b868880df0424502806b143603144f08205141a0cc44f7859f04461f0443d8a0d0b7e03144f0816110b217a43ab88750a9a0504509406b8226167c11180c513c20424502816110b2057c2ed826106d2482c5938ef107d6026410f861d0c4601ac09c84e113de21bc1c584bf13ee467c3cd85c1141a1f0403785e50a9a284a0afc0c513c2042450289870416170c133836b02961b6419989ff0c3a138c04d8fbb13dd05061a885d91f3104de7798f2113a60d2c4c340c5818a044e08484d1140903160848a05018a27bc1f7869f0d46286c01384430b7e0494186811314190496273879b1002128425d41138a1e1a7c50d86a3004e16fc221859d021228141f786710eea1f042b88c8b1e5617a410486df126503160898933041a137c0848a050ce21a7c3518a1b004e45ac2df8a0d13ee0fcc2b880c48227137c191810902aa02a47e386170c3a1a7c45e816f02e6044c8e341098d46009c26e81610d3e286c3408e8513de110c26b81d9028a27fa07ac661078609b2062c79b10021f82058c3db043502b6075811d09220b8a04fc06300ce12cc679400f9bca35640078ce5013e377c2828de9030e0dfa04fc09f1a5e003c672830f036a04d409b8d0b1b9a037c0568dd7006a1b9c36d8bbd1ba902b6685800f19ca35640bd81871a8e37a42818de7015a157c202841f11a632e2056c09f1a5e376424089f30576375204fcde5001e33946ac81831bd20c3c09881b511a1003e6ac800f1a8e0dfc0bb8d2f02fe37a46f280bd013e059468580df0a0a377c1f280ad026e0afa056cdd51ab202f41c88dcc813f35640078d4706fe05fc062400f9ab2003c6978123027202b40c580b1017a027c1b0819309fe1be425a86f10e0d027e0078d2f1ab2048c05e847f0a19003e058800f1ab203ac04f812b1bca373417c82e305e9027e05881851bd2003c0758ec30c7a03d40b48cb9013e40a416382f502be090445a8124813f003c07a816919723b0c15880b1030a37a4075812d068635646198c2f1b9a438c433809f0df610dc16d8f311bb204748948495093609dc0af40f59ab202c40c280c585be37a2058c00f018a04e40568dd7031e06241268db107020bec075812f09260242007cd59017a342c1d78d0b1ab2049c4338d591a1602f448a8d0b1ab2049c09c91e7001e34bc0708085015a1be43788141096a02c41a1818f01ea10d46ef91351bc903d624b84ff06c60f1c6f240b1810a342c07086f90de205041f980c5027e083c37d8f310b9e003c6978d59186630bc6eb81851bd2141421b84b71bbe37646f383d9197206e489485a51da64262007cd0b01c23564093802f0272031404280bd007e02b4617810903120d0c07a86f90df61bfc36786e50de21b6c05888cf062204fc2e7865504960a54007820f0ca60bb207acd0b1ab202f448a400f88fe07040e186bf001e0f241d8838507823762062cd590c1a031469781230d9e1be483e40c586be3564306813907e20c4c19e8dcd018a379407585d301ea0be4116433d8d9e1be48718d5886270fc41af8d590c1a1b3c37c8139017a02b40c7833d05f603ac09c80c5025e124c189822c87e3356430686cf0df202f41f8436585ce0c421afcd59017a18346d883651b0a1b4c1fa86cf0df21c241af82b10c7a40ac0af81690cf90fd636786f907e235621b2cd590c1a1b3c37c80bd06ca0fc648a8d0a86cb356430686cf0df202f41af82cb21c637321afcd591d862054697433d9b9a04ac0c94311824640da187cfdd1bc90b8e244809085bf140c6f342bf922a20b437c4207840e1c12159c20b04ce232a14cc7b10f321e1454b82bf0d390a5e45788f306be240a139c5db0d29092e04280df0df21bec36786e50de21b6c3de87d7027e130c32a846a813f01fc061868b1d7e3f1437d86fd0b9e3cc439f915d013e0c441f6820b0b4a0794390423b84963f12110c5b9004d07462ce91ce81e7498c39140898bba13740448ac50a5a4834559408989ba0ecc04484e909c62ab2044c3b309ba133c0de80f300e20224563878f14d90226038864708b219c411081d10c7616bc39b8799097a12ec044857b07ea1dcc14b82990476103c2f582df23021e0211dc0710c62191c22c87e90fce1e0c3b587cb090e1bda110c67100e2191c22c88c52172159414b82990fd21f9c01983971e061dac25e84bb090e47520e8ca6f0f1e2b3a079c3b30c8e116425484dd099e06f411081d1241e1fc40798aaf0c8e07443f884590c7616bc39b85eb0f321e9c3c084bd0a1614243b584470a763f6a110cac7145a1a7c3c7860b06b63a3c64f8ca314da27a46ff859704e506f61d9864d037a0b6c22c823b099e137427582b304423c6c3ff88030f66074456280f30e6e2b02159c3b3047613ac26e86830d4612a427f8e66844313ac22c864d004e228444f8ac30c62088211dd2470476228c159423b876608ec8b5864d14e21ffc3d990b911360ace341807484771a0c4538074844329ec0e883ad09061fc41b28f0a837b0ecc32681bd14660884516918f24ea28bc51890b9205a29c2110c3b3037a28cc318864d0cde088451886a3058a272c25482b70faa0acc70b4221876613c40de864d14e2074440141bd8766193433781bd04760b8c3188197044229cc3ea828d1d5108861d981bd0476) (ReplayFast.packedGroup 6 0x9c92386a309be3a3c0de848511fd00f600184eb00c601840328067007a133c268924722d6239c55188de807b18c4002843b000613ac22c864d0a12001c0ec87a70f4617343d98483106a19947a688e6803f006400180050876235c466845b09a2190c273801d91ea142200dc00500c2019c93a845280330014030806708a61a8c0028f61084e39bc2d64015903e4382003ce190d09000e0018007000a01840338015121e114c026804b0bde4a9200ac0070d46000c491800508760184033891f08aa137c8b583a71205000e00386a1000500462d08098800f001c002806100ce27742264007800e0014479843b241a2322001c0030009001e002806100ce114c22685ab07f6136c0a68678800b00440028015123e006c00c801d003e0ce42e58006802b00f42e08007800e03d40798011002a1384023809f009a04dc66e884f0246064c37c86cf0dca0124076835906ba03a417380ab06e6003c124903b015e20fc41780870fbd03a609181930df21b9429d8847021621c442f882b0c9a03a404a404985d245bc899403d800e004400a84e1008e027c026804b009223242df813710ee00f49408139020e218c8e8865b10920c2446186331d06152c2a991d91175041e1a387df1a72359410881230d1500f609b887706b2218c0cb88c2802b01840268019008e012421888c9026e21dc8d3829f06b20d7409c836e80230014003804b0bae004400a803d1f120dc445d883310c6071c1b08dba807b004427e84a905e10056003800500220134023809f06c203b2008c1370282005408385d70036006400e801f00ca019c2b588330672175c0088553117500461a1804b008e004200ac5d700ca019c01e88870af20054445403d807a0506013834313ba48fc7478697114e23bc29c88fe807b0d0c2eb8141007a144432281510b6e11bc9588697133e133c42a84e103b6239a0a8c5d7007a019403380158ad6005201ec90908de3a3c26f84dd241e00f20a0c065020e0184145834306fd005602680470aa6005404f4107868609ec13986170829001600280070b524014031804b0092019473786170c3a0c1c190837c81eb011c04f804d00922a1c69e40ed9c5610cc7124005800e0014026804709c210c42708063009a012403384b3093e350c7248481116500160768361000a2322079c047013e01340258dbf0866370a076c343000a230c80987fd1e06491c26f84dd11261ec445b4005800e16a48028e8f00ce018c023809f009a001421984b31c910016076801f00ce0ea47b78e3b000a369a076c06300ce174421f84af1cad00160268e45008e027c025806500ce15a472f8005086614d46e140b39f62414c30a40ab9bf610cc6fb400781da1a8c34f8141016603cc270801f00ce0e940038f8d0a9601640af88c880b3492c2984007828202cc07984e100c20064003805909ba48c4055814d02dd016601e80591206159c44d40598aaa2a8c14b403d80c60184032806711be475c44b400780ca019c2b68141016603cc031801b020e3dbc0a8803d00c2006405580f300ca019c2b6801b00c6041c0a886751ede12cc270804b009201640b8800706420582003c019003e001c07a417189ba022440d88f300da236a02cc17f02d500f601e806300ce0d6402c91c5250100f6024806300ce12cc00d810707ba007c1d2903107aa02cc026804b007a011c032832102e20ddc0bf8335019a3c8c42b819482e3012c024816190ae0ae4170884282a3018c03384b300c20134025870f1f8e185c2a38bc110890506059869f028103ce34f84e1123e190c0a088a301e6133c26e88e70f62116c3cc8737090a23ea079c91f0036006400e801f22d623ec28781511f8e1a0440e8589095a0ce444385cb01e5054647d806500ce15b4026804b0c2e151c23689088283018c026804900ce137c0a98fbb09664a141da929709fd03b635180270d3e0184026804b0032007403280670282248c2df88c301da160c2c485990b6a16dc2d7856d095a229c41080ab036e151444583ed066e243441e87cf100903b6031801b02a21374076929682a3230c90688ee82831104461413786a6052c94040b38d461a7c09b88c9117e230c32181410a621ffc0a887850f66463c31d85af016622da0a8c8c3117e2a8c45c414189ce13ac45b88e5116504de09b806500ce248c48f814102be15b4481855502a1057e8c7920f11e5054602680471c9633d42198e5a828313a427288db11ca23ca09bc04d00c6019c259804709da33c2099c59b0265044e2e08efc82130fbc16a40c58c7215f2037c20f232901ae0358edb018a2814084806f00d6168c2d0893313de137c237410980d6031450283ef1ec227ba062c06b02c21374472814d1f4e19e44ff8a0d07f627dc6a089ee80df01ac037893308de137c74789ef141a06a44fb406f89a2116c084806f1436139c3f680c480df01bc4f0820d0ce601ac7c483710d26261c4e98a130b920d140cd85d50a9609941338171004d0426268845b09c212ec3cc879d0d1e031450d84fd13fe27dc227825714250316035806f13c2104c1a489870a463d8401389ef1d1e0cc4506409988b60fbc7d64039885646741ef80a920d643940a8803880df01bc790898680df21640378753140901be03586af06aa286a035c06b1266031430989e080d701ac351802680d7)))) (q (q (ReplayFast.packedGroup 6 0x112c06a83f8815300e4049806f00f2177406380a90876110c0af89ab085626e20afcfe311c1031e54e89a523ae3f8c53b40a980f2024c01c806f028e098c03880c7015204dc58c40a98b3615548eb8b1b0a5614940548395034610b20a3c4df09ba2c648eb8ac6818f00e404980790b822bd403c80930b8216f401c807123ae02a47f189b0815328d44d5842f15a901be05484df099e031c049803900f216dc56d806f1392170c57f810ba14206a43cd810b165d01be0378afe818f024c01c80c7028b01e42ce920f08860f8c29580d1843a10a2063c093007201e490780a909be2ad2054c079241e024c01c8429012b024c03c85dd0289024e049869f08dd024e26e80790b6e024c04a91d71ff6031c054806d24f62a12063c07901263fec04a859d088614ac8eb84dd00e2031c03c859d088614ac036920f07c6087451b40c78d3e3a3c5898a79149502a69418a8c812b137c04a409389be01e40358093012b3fec04440938c72137426780790886025454983ef0d3e3a3c54d8f45012613843e8409580f213742db80a901a216dc0638095060a1052063c69f018d036e287839d104e1602063c20f00f2170c1f786730886167426f84cf0bba112c64888070b021e6c3bb90a108160e7457940a98ce61a7c20a8e8f0c2e2c5c74b89b70b86083c8ca8aec80df110c1f785c1214201bc3cd4095937e06a44d740938a9a031a037c7c10eea167420885e9013a099480140398282024c03580391526116c31c80790b7e1a0c2ee84e709a20a3c512806f012a29d2037c4d109ce16fc1f78f45024a042c54d4039812601ac0a080790b7e16dc148803909ce01bc1f7859d09a6110c09287750f82042c208880510220274132823d0412201c3078609012d01be27382910c72116c264858d0d0601e42ee806f069202a426f8fe3028a1ed2054ca3315a610bc4d4406f882613343ce8139214249dc55940398c7201e414885bf0d0619bc2ee8039162e166c0548a51028a137c5628443073a208c58e842f15da01bc4db40a9852218e401c8b1700f216fc2db90cd0c9e0d1c40087ff0ffa084c749845f01b62b1426f80a91fc605bc7f689b681b71f043ba822308860e7426b80db088a10341049049065d00e603c85bf0cde088c0aa8905158a110c01c8a51219a193c1a388010ffe1ff43ba87c1061a3a4c84e857f0af6152c19787dd1f1a117c1ca84452092103201cc155120a01e456284430b7e24a457683ed061a200478d8039038a10bc4db4093812605063418136812b137c0a24093828e0504321807901262a8c40d815f09be02a40aa8fe3151a26cc14892550129057e03c815b958245ac267871d155905261a5830b1285024e270868300f2177449382a506b2051408d819109be06340b3803b01260dea0a3c141098e01e440d8aa313d20554500414180f205040a3845b0c62190c2df866f101e1f5426884e7075a00743ff829b088e1e148a68478828f190c03c85bf0aba139c55189d702aa276a0a0c45b0c62190c03c85bf0cde203c3ea84d10ffe18447df40af88da08742424079815e1a8c03c8359247901e67478f6125620a141c1828100f20c8449082cc815f02bc7fd80af13ba050427a869f15862c0c5758e8f1a822c520a0c4b5015e050437683b31562095c3cc84e315a21a3c2274141804e480457084e30d3e35c47478af081ef19bc47540db873a3d043ba901519ce1032057c137015e036c074c69b1646138c58840db82b6137c05784a9026e133c30980e306b2009c225814109fe32647098e531c5a10f4425838d064a06f43188050815f04dc0ad84cf0c26038c1ac802709be03dc09c8167007611dc1bd806709c2057c0a0406782363b9201dc1470292458408d866106b202bc253817d00ce00ec18340af86b216dc30d80e906f2402a01dc319063619842db822d0c760b6401d823f0b2a012c75a802b077a0582033c44b063216dc30e8629054e019c179900b06f200ec33687db01b61d6405790d302c33dc40eb415f8ce2184c0719161004e494c1468fd9097e1eac3d18509087a080432186330fa903de09b815b099e184c0719161023619841ac802709be16dc0c4814102be0c24929847703020dec30e8629019e03dc0b5827103ad057e15b8ad901ff480457e40e3804e07b4047845b0c620adc2738643012e0eac241801d0256032c0c987810df611e436d82b501c603fa0adc13720c63f1c013861d0c5a3aa40a2808f0c8605460f6814d88b61344273822b012e3f5c51e41458b6e01d47e3861d0c36185c8b5846f20c6046c1ac9253060e0c641bc82d9071e3b7c11c80a71d6a02bc1de81d720be15020a0cb23022f045c561413789ba051403a41178a362baa068c63b01a1042e26983ef08860c32083c6430bce068c2e240f584460ac419d81a50cad03ce1b0926c81db04c404c40398b9a47d2001c003007102d600180b48057000c01540a38006028a03ac00300e903a60018198815f000c49840ab80061ada04fc003077d026600186d4810f000c5b7407d80061d4a033c00305510196001815a80c7000c39e406180061ca2026c0030e21012e00182828093000c03e40479f16110c3ca403d8b3e0aca00fc3fd0fa5006e2a585b3043100662df8790800b13ac3418a71022d000e00180190036007c2758005087600f447784d103b2) (q (ReplayFast.packedGroup 6 0x268c4ee869f132a3a3c01dd1d7133900e601589a509ee16a44cd899713ba10544ca863b03522672015c02b132d00de317864308b613441d684850906079c00e402b9346190c0108fa91335008693a89971342268c1e288010f8224bc4ce920f231e266a00dc6310c9e19bc3ea82dd056d005e2ce84430a55003601c8153001a01e42db9061002e0a7418b92530111003603c80390b6e418401d80171f2600340b28f9d2462006c2f380690346475c04a401b8036005c01c85b720c2133c918807908860764010802588860272010d1611601006e03c8017007216dc830800d02ca3e74918801b020e179c0d18929152e2a4c4db8aed041e03da00dc5b70072418400681691fc1005e2db803920c200340b48fe10072054c00d80170366068c01285b720c200340b28f9d099e48c403c80370c86171438e8aae803700e400b81b30346009400d80790b7e003408185b720c205a4015806104ca011c0b28f9d099e48c4010880504fa1f041f78124804b009400b402b802e00ac012c0390b6e418400681651f3a00ec0a98e7d007206cc0d185b720c200340b28f9d00760092015c00d0072005c16481b3034616dc8308169008e05947ce8103099e48c40a9863d00f216fc00d8465045a190432e802b00420132015c597006e01642e2802a806f28cc5668a75052a024a015c4e704f9005e2db803920c200340b49005046e005c3148042802f16dc01c9061001a05a40a98079200a041411b803b0c0e0994081823f005608242ca81651f3a03e4267923100960ddc7b880170c7e0e4c1dc83bb006e0a940de80a70dc204cc04d827c802f16dc01c9061001a05a411b8017008e401408280a500de07540a980790b2a040c11f802b00963dc41bb803b0c0e09940b28f9d24620e548a583a10a92029c3da80ef2376246c95980ab124e00641a583490b3a2872055c0390b6e418400681651f3a00ec0a980691cf9029e2ee844b1c4e23842969197256502961bc9092808f0854201404386f20b4201bc0430f7600da021c0430d662a547a28a9c808716744418673014a011c0218a52814b2c645858b2902122702023c2950ce6010c5838635073a039423d40438a7e1e1c34e4037946a2b3c5638a7715aa26ac31a82950ce2153406e401b807216dc830800d02ca3e74267923102a6010c03c400d8b6e00e483084cf2462054c03c814f0036180416781a3036600dc0068043837a010c22181d9202a01ec3d78a43150639dc8664043837a110c2df81d9160241b4522400d806e00e400d82cf036601e42db90610076133c91881530112003458c8b0b0cd6011a006c0790072054c2db9061246200ec00d82cf034600dc04484cf001900de01c801b0c0200ec0a78153006e39f401c8153006e48c42db9061099e01e40a7801b0c020b4c16781b3008618d4337828d012628b43ea86431465024e31a866f0c9e1f5453690cd10061ac41a04043945e2b043278fa9155d00de03c80392462053c00d82cf036600dc02184430126292c04ec4e707c5024e03c80392462053c00d8601059e06cc01b85bf0086193c026c55d04f9010e03c80370072006c16781ad034618042ef85b720c2053c26792310043110c2df8635202a0e7403d85250f5e1edc3b2854d1cee1ddc3e9840d100a02741328021200619b40ff876f062a3b9a01bc03900360b3c0d981a30c0200ec0a78025a46201a403d86c6803700e42db900520c2053c00d81a3036606b40ce8043006e024c0128079061200ec2db8039200a48c431e806906f20084026822d0c8214bc04ac07b1649009618485b700724014918863d00f20de4010804d045a190432e84430b7e16742ee855d04fa18d4297839d10462c72010c02500420294030409380f200e42db900520c2006c0218037036606740d681a3029e48c40a9863d01260254026846508ce02941bc8060812b0c241168641012a0adc5198a750a6e2b3204ac27d0a5e2b12049c03902a600ec0a78e7c801b1eec0064069807200ec9188b19028a2cba033c6351f0611d2021c039095200ec918815300f2177422582a509fe394c2ee88e1088606f200dc03905ae0a74314862500d201bc01d85b720c2133c918900502a601e42ee837506f20c7c11b823920ca02740538167041200ac02482fd1ee2006c044811d0886376c02180ab040e0e4a021c4430b3a0ac411180670bc2063427087eb0d8e0764113401b80720b5c31485b7200a01e42ee906100760de48328069047200ac18f806f046e029c0248f7107920bf40b380a51dbe0a74150901d03aa0dd4312862302a618f43b783b91d12127425185630306010c00d88e108861104310834e8037033415882231bb6242c033801b107221e4381406f8072214401c85b720c206bc0b4827f046d019e68f8d6f1c1a352c0938eb123cd00ee92e80398c26000e03c8039012601bc001863b02aa2034563859d08862c94363852b163e01e431d880d085e26e42e18155158e45ac22184cf0bba2bbc1f6830d0f5246dc2848b0709c206441ac811b019e019c0c6803b06f5000e0018039012601bc03c8147018e025436340c7812604da054ca0f23ae27c2001c0790152170c049803900de17745548b25165e19cc10780c700062b6a063d19515fd02a601c809300de01e42ee85b701522c9459789c909ba3f8c80e8adb11c2) (ReplayFast.packedGroup 6 0x2052014c5130a222362011c0c1000231240058ba50082013c28a85130d4e00243738433021a216c62640098a2a144c34c400198aa2f3c02b8c5107ca00047d08c34800300245c2800108e63162000c5130a1e008c02d8b4d005210141cf83cb189a0f4c62f805718a2105c0618009170a002c5d280df009e245c8a680f10df60ac415e822307322fac0008b6d0bda23c2014c0c300ae31440048b85006600a41e58c4d0abe2db41cc883080b7015c62883e5129d00a60058ba50082013c44e80291839015e1e88009170a2f3c254803f80162e94289851108fe043c62685050916316a004c0230a26143c09a800918be0f4c1cf8913007d00a60df8c62801300240d38c508013143c2898023001200a41cf403f98a200a62048407169a05a462c400980ba0f441e58c51189a00245b680d307ce318a004c13500c630741f4800b174a00a404381fb186a002460240298a2a144406b8b4d00523014124833f039500a606b8b4d00162e94027853d22ae0f1c014847f20e6247416d824311ba0442011cbcf0ebe1b940058ba518aa008c5c2813500ae03240658069007e30746288c051776028c1b28c3480af2f3c3b086fb001620545d24023979e31543b086fb122a2f3c3ad86e30ec61c340058ba500ae032406180cb183a2d3462880a3098611cc61a82b118b201e420f802317d501160f781f100dd00fe06181631699002e0308c49006614542898bcf00be2e140058c5b030605e45b68bbb007e02f404280e10d4a22c2005c00b179e14146288c5507ca12c2005c05f170a2f3c0308c4900b6144c288850f08fe046408a809118b614146288c5518c6437c6268045079607a43b487670ec20e7c20281bf2312307462f81f10015017e02d889500be316c048c48d18a9017e02d889508fe04b40758bcf00c23124019804f0a2214142818c5118aa31641f290df0922122462680911d8646240b48045079607a461a8277169a1d9c02f886501861aaa049c50518b5018662a81311d91017e06c813101da018c42e81df03fa317c6028beb00621444287806100be07343b6405b80b6315203cc5150a1e0af40d5406f986a454462f405f891e3134022804f00c20f3c02f4069819603246288c1d00cf07dc04c40618a26144423f848f189a0f3c1db405b823612a2027c5150a22016c5e781270256048c5c28c35174a018416d82f71d86301482a804e80c32f3c0918ba5024e2e140958c3518aa047c056404f8a2a143c15882cb03562faa00ac34904ce0052026c0430d5a00f2023c671009d010e25a803900862a9c9078a808087010c50c920f13f1010e006804312f60cec28f8551064600f425a84df1f76134430b861d01c6366416c90c91e95010e2cd800d08b6147c13184d1008e013438c8043034a0cec117404d807a134426f800d0a3e1eac3a290a1009a3cfc4ad81a506763662023c03d001a147c1318265008e1eac3a290a1009b00f426884df001a147c4ad81a5067642646cc834321920dea023c59b0f5e1f8c395829108b610142688043034a0cec134826b200e0b0c2ab85e301fa4834463806680871f9c3c087af0b3625f42aa84570c060af423c403d801a011c02186370a1e19c40ab845b009a22b4454895314ee168c0d282910676083403080691ee6486411981f100ce00f405080fd0d920b0c2ad87130e621cac09d8f410e8a1c042939099072e1aa436082eb048e01ba034c33b0522069422d86370e361cbc10982c10cc62b6a033c20d06760a440d285a308b618dc35e86c900ce01a4119871b0e321cbc10987450582426433182e5109901be29981ce80d300f40504067841a0cec14881a50b4618dc2ad87c3027a0282030c55915b500f619d808107ee00f2026c043009606a44ad404b834a01ea023c0470086012c3d79007001a254a025c0470086012c02683f31569013622d859b0bba18dc28f850f0ce22b6c2a18a35009a29dc14882170e0226ac322864715aa2afc39d81d306d9013625a80388097011c025804309a222a4456845b0c6e00344a985a3034a401c03387af0f6e1ee41cd83970f561ac43c4871f214212ec23c857f07ee03f407d850b0a12032c2248f290efe1df43548f3105261b048a281e30461012e2728ab4808f116c26a82028087171c4f8403d88b60834148855b065a1d2c3a68f410f3a297423984c08077133c2b7890480730d4c01c91ef040900e601c803b02ae19bc7798ea90ef218741468fbb007a190c455403d89ce134422d85bf00d620441478a331e8a296201dc157007200ec58b8635001a3bcc7548779095a3c844b38a510c4601ac2c789b7034a1eb41a58687163a00f4400403b8072055c754861d1f7602fc270881b0fed00e60ab866f1de63aa43bc8f2102960a341028175004e3f4c32187d5140626d452785cd0291007622d8e6f0c5a1a8c32182b7090608a400e83ad06121e043f380cb02560df43fc84751d4e0d0c1e881f30d1a224200fc555003e4272015ca9314fe06a454d40218056008401c869f24d2266a015c02b1349008601089a51346010c4cd89dd24ea463c4ca803b1341010e01089a5007300e44cc84e313461a7c4ee8e8f132a35c44ce4021934625fc01c899909d600844cd8043134201b4551899502aa2672021c0390d463d8474784a9132a267414c8e16807300ac4d280391342))) (q (q (ReplayFast.packedGroup 6 0xee26983ef024a16742df88070c121572018c0110d461a7c5928031164a2b6c01d80268057004434f86a3004e00ac592803115b600ee57f85c1021500c6008869f09be054c8b5804d165d00ae01c80110d46009c34f80310076004c47688e9158a003426f815312ce45ac0358b170d2200aa01dc00d08261e748508a7f09ce104c3ce90a100221a8c01391cd0ffa3a4c4ac909900d6054c55940318d1a0044351802708861a7c009800d12ce018c8e687fd10063a4c358909900d600ec284402b80c64732009c03915250046008802b004d0046008806b00d2015c2ee8f61001a004c4a840119d1e00347b0914f004e012c018895100ee110c31a80108097453c01392351ec2004c562403180d2083480285990b06453c013804b1d1e3d848e88073159a00d4519850f0c6a23040188ada80e7453c01380138886009c0349235001a3d842258012809748d47b080691d1e003492382790066009c747800922da25444b3804b00ed01a60168e8f153618d47b08a75001a251491a8a9300f60694035914f004e012e2218010802719cc7478749120a004c5598aed12b22bcc1f7820d1e8a3ebc06d84e100c62b8c2dd8f148027241474787490b82004c02588e312cd012e339820d0b823a3c2808b171922011a009c905158a254456684e507e6004c780402ba4ea0b1403586a300560034747806900e62bb44ac804b15e501ce3518e8f001a0b140358073162e10044b34073801a1a8c74782c500d606a4037c05700ed01a63518e8f001a3d840158673158a254455983f321422b343cd87f5224226a2015c0391ec229d4747802a80cf244456240639252067a030c82514a61394520405d80be295c0308a4500ba1e9452d401d89ce0072030c06114b6017c0798a5680c3296402f8a5709d61a8c93a92471ec2292c267801c80bf017452d869f00ba296c1b08f91147637fc522844114aa017c27d84391495017e02e8a5b1f22291451d84e90e7101760168a2102822964525864300a5016e26e807480af0cec004405388b6139c26884830fce1e043188071056e3a9c017847903e60a4414d9078809f2c8c0268b2c8093012457584e315c1012627484e51605003e0068e8f005a275c18089ed13d6155449680491302099c00783a3230a41c41008e5e809300242aa83571e1a0df44f883090c8616fc33386c50fdd011601e8ace80830f14776892e807f014c80a401189aa004201ac4df011100ce3188810806319c4157402f8ce21f52016c07d007100a60548a188047185c17f40099c2e00240148d35005a346c01188130fad008e707802d1a361b9437c8023122a358a011c0cb1ac5002601683e50012008c4a7816a80470024016816c8013002423f802d1a36358c011802f198a059c20e8e1b08e63812011c00908fe00a469a802d1a36037c090810d0dca1be46b183e521de245c66240099ac600241f2887f1be600a469a802d1a36037c8a688151ec6008c37c86e517720b6c17381f51b6d00be0148d35005a346c06f90ff0dca1be448b402d9c2e04d46b1802f1c36141c016402f8952358c0148d3502ca3524073802f026a02c470384cf09c2048c23f88cf0dce1bac0b48f310de61d746628081037244a437a813f080a16941068e8f240e38141a688d508fa07e4861402f9ac600a469a8e1d0a0a140c7078e1b1c2e0f940b281350956352423f9033119e05a467486e7198a034c79881b9080a1e32014ce170262358c0148e1d0a0a00b64898e0e8013030c0048cc48053385c0c181791a92358c67480850052381c0178d1b024e00b40c28e01047637540518e0f0866219a016c0291c0e05e46a48ce9026200b40c28e00805304c401490d8805f05e46a48131005203ac0c288950306380416d8ce9005a04bc76182591b6e0ac41658e05049a45446cd8e1f0a4202ca016c0851ac637cc09588671f8a08ec219824d1baa383c0338db68053123470b4009819202f46ea8ce9181a02f4674808b019237540658e0f017210642108008804703e46f9812b05623d8c0118e01006a1b9437c88151d7e02e406580c9017a33147078dd519d208d4046825b04a609d2011c2430256008c6db82e703ca1ba437e8815017a05ec674402384860aac12a822300e6003a005c31d0d6a0b42004c25d016d000662a802d004600245b680310002312420d89008013144c28a800b174a00b45c280df005201040188b4d00fe1a9c37386d10d4a00bc6268023009e00243eb8bb91d0211fc1d882db04860a8c0e08c0503ea2fac02281eb183a028c61a400980162e940168b8501be00a40208031169a01fc05d8008805f00046248389004644dc62d8ba7005e3162018c00118921e2c011402f8a062f3a016cc55026a244c011402980023124011802f170a00c45f5802d169a315406b83df026a06c4024402398a22f3c011802f005a2e145a681690065008e6288bcf0126008c0be8028804700a4628800b174a2db401f8b8501be008c03f8b4d02ce31645e7850718a100fe5e78c5102ca00ce2838c5880532f3c5dd8c5100ae02045a680330de6141c5e7800b174a31440658001189231541f0857b0c0a183c62c842302d2452c5c28c4d079a00a423a803f09021e043d58745097621fc0a18c3510d20ca202bc00b174a039c02085150a261a9c019c6fb179e002c5d28c510196) (ReplayFast.packedGroup 6 0x3ed2003c38d000e16fc94940138c62190c273802f08b60adc146848306120b4c3c091e0801f1344005c6330c8619bc273845b101e002c3ec400d8c8606942e2400b8c1e184404b4001801e009c00581570022000400691d7153900360058001004e003c008800d23ae008458c400d801a002c0098001004e1774007840500221374014844309ae0cec70591fb1c21003600680010022009c00791d700ed000600680270016003c0ab8011231e005c2218001128e25a403883e3043a24f2000c00f004e110c00881570016463c00b8013004601c400089d5140e08741f1400182ae003c005918f0002008e54a9201150100062d7801102ae003c00580270886463c00b802322d6133c31d859d0bba004c2028673041a0cec000802b0d8e197c2258aef1c120fb42e082710f921f143618e731a2a1e1c3f787cf1da211c42f5866303a100ae038844307c6087403040278026002c0078157002218c40138aa70056463c07f8b2280572864006897b06760834148804f165a154426e81010f5e1ee43a2871f0e660cb435c91cb0585009e0058011002618c400781570d46003493a8e6f1d1e185c30e802700562a7458c8f47141e0834148833b00021d3c1ac805102720dfc585809f023612949518bb3031100ae0268a0700ae2a52013c077009a25a2009c00b001e055c162802700562cb4047814f062e072426b801280570b140058027001e055c008916b231e133c0478b23029e18c41f780f911f2458407440278022055c007800b006200ac0a7918f002e009c36340318056053c005800f02ae00448eb8f468057002c0078157002200ac01891d700422a72018c02b001e110c006859d058a18f400581570022475c29581471e8e2ca434083170392197c0ac402b801e110c00880f90c7a002c0ab85af231e45ac2678017005600c458386471e6e24aa018c44300da2a2c1f18071102d00ae0088157001e002c8c78017004e002c0ab91610d8d009e22183e3241e0342011cb1f0af20f8c038821d14c1004e07c81a3007d002e079869f0026002c13c4021888616748eb83e30a5601c410e805c80271a7c00780131d1e00340ab8ffb06c212a434b8e1709c2008c2428a0b12be01da005c69f001e004c25a84d302ae004430590051ff6095c1b084a9111e1cd434b837d001638bc27080210047110c1f140219c2e0ac402a83271a9a05940bc817d0342348c6a1825f203e0d1411040138d3e003c202801309ba49d48b1844b09520d9a009c01300420044007815723ae01c40798a908043008c009869f001e004401082c504f213748eb8a4e80470034009869f001e055c008835b242e093c786923f0b76475c548864b15d619cc8ca4021801a1a7c0ab8011246a287c49c80571081004e34f815700263884305827900ba004426e91ae8027004c1b0917a80271a7c0ab800d09ba3a3c546806f1401003e0ab800f00262774010869f001a3a3c4f5806f14dd008634f80111c420bbc3058a2f00e229ba009c00f00262b3c01086a315b2463c563920f15690086009800f0559004e007801300421ab47dd863b165a483c57a40218022003435681531f76186c31d8b1900ee2cb450780711f8208342cf833b00be0a4409c832d15ea1d2c22087c10a563bdc0898b290a96099c83389c08027003c0ab8a9d02aa29da007c157001e004c53b80210d5a2a9a010c15700422a542ee815300850086008862f02ae13644f19275154e155454085c108820034552852480271a7c4ee801304f2008426e8a6c8043277400982c514e6004434f92b1127e40142cc867100463e04534867f071a00842e0820b070d008e4ee8013058a29cc34f803504f1004e4ee89d70d3e0044006893f0b4606940098023143a192429780f314e5008e1ad92171bfe29cc2bc834f0a55004e184830b06fa0d6c50e400f8a3e055c008800d0026003c01386ad02a63eec027804d0aaa1b1c503896910120cec0d2826f0b8a0d0c2d386450612472401140278026003c28f8ac7004e2b641628044804f055c009800f158e39f401e9161006a01d2007c0f313ba00447fd8257001e0ecc5688ac308b62ac402486dc801f277400880710d3e003428f85550b36009c267802b0c160dc400784e101ea15dc4a4402b945a483c514402780222774038869f001a45ec13c834306b6003c72689368027004493a84dd026e48fc34f89dd22c60d6c1d980710c8e28a481c8a308023004c472801300221a7c02d401380221a8c013869f207a00ac0188033002600341a3834912ce29444db859f041a00e4562844300762c14275864d14e2006440087ff04ca1f04904909d062e152c03590670522031458e403b8b7e40f405a81c5163a018c5768f1b0a224a4201cc033005600c40098349136e0d1c528800d12ce23a4476834300221a7c26f81531f7645ac03a806b162e02d492d8691244e2c72019c00d0076011c55989590022011c00680310d4600ac01c84df02a63eec8b5803314fe116c27380270b7e1344035828f06860cec57981a51b320b648648023147d011e00886a3004e00ec034800d009600c42df84d1045218240234069801a167c3a4815512a1012e01c80110d46009c9078959041a29fa01dc0110d46009c01885bf0056167422183ef09a604943ba87c11e56427440281f10076020c12282252175)) (q (ReplayFast.packedGroup 5 0x22144408a991f5200da005c001000600442df800e800f003400480030002004400384cf002629cc2df800a8027004431980010006139c32183ef005e0adc15a88f8800f004400680090002000c273800722d6005400980011036004200ac001002229cc5518a6e802702bc54c400d8022000432180530005002600080030022001c351835906fa0c2415b4003800639bc0068fbb0022000401181168007003400880010c76004c01181170046001400180110002001c32186a30a4600243b88309081e1fbc3f38f411cee00544ec92391305005600a8a8d128204045364015867648e449240138c76003400280110002001c321868300061ab426f861d0c3618c41ac8c951522280c4b28b1500ea0a4419d81a51dc6494c3f483090e5900360088001000e190c341801306b200347dd84df00ea496c77184e122ea1f9a006c0050046000c008800113d22534006815a80270004008881b0b3a110c295851b000a001c341800300460a942df8ae9016a48cc4d6801512a90016003800522c2054c00081bd088616740038011020e16fc0118317060603e431e86430d060d648e8837b00ea099426786770bd200643e991e90cd500160038023062e0c0c07c8153058a004400086430026014c0038317060603e4162801100022b0c26b800522c22c0a009ca7309ae00140098a8902522a42003c0110002008c00f802d003a177400380671036135c00d8016800f000400e85bf0022007c003802d0c86014c2ae84d10016275a00ec0110002001c011801f005a008435185a9248e3a3c267801d0c8619bc13e806703ba117467b846d08b2152c113828906550086341802103c1008e0a08000804318c4321814c803f001c01680110002190c3418fbb0d5a137c03a862d0c7639b40a885bf003e017413e8197001e276a00fc555124e0162003c02d058a0084003801f002200040cb851b1479007e0088001000e008440d801b8002004449380110002065c321918f251a0172003c021000218f40088643003613748c786810b0e1664003881b09c213ac03284c50542118c00f8a84800f006c010815300020b14008864304a2135c003401b8042000416286830022008c51181e109ce190c00d8efe804700840a982c50046135c00b4023804a0002010c153058a0004008802114e6008c53684d10025008e0008011231e29bc02082868043054c00082c50022190c0cb8a3100a6019c8c7805d008228a200bc01100021a0c0f68a6d0886005c40088250a61005e2ce80010b7e1a0c00887c10eae155413e830d07da06ea002c64309d640843c087891cee1dac3f88685000a057475385bb0cbe) (ReplayFast.packedGroup 1 0x16800900060014006800713be000400883d70ffe1ecc002864309a2116c85c873713b5001e00680090002000c27380110c86001c7dd863b0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25643 : (runProg 6 (evenMask 217) (s25643,get4 s25643 0) p25643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h15 h42 h44 h48 h62 h64 h78 h79 h94 h96 h103 h106 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have good : Claims4 f s25643 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3884,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1012 68),Z5391,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1917 117),Z6402,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2911,(R (R Z7740 u64 64) u94 94),Z2911,Z2911⟩⟩,⟨⟨(R u1 Z180 1),Z4405,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1221,(R Z5541 u103 103),Z1221,Z1221⟩,⟨Z2207,Z6618,Z2207,Z2207⟩,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨(R u78 Z467 78),Z4690,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1390,Z5790,Z1390,Z1390⟩,⟨(R u48 Z2456 48),Z7089,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3477⟩,⟨⟨(R u79 Z748 79),Z5196,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u96 (R Z1657 u80 80) 96),Z6122,(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R u53 Z2736 53),(R Z7502 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4180 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),Z5425,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,Z6462,Z1966,Z1966⟩,⟨(R u121 Z2937 121),(R Z7775 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4499,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1270 121),(R Z5578 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2238,(R (R Z6686 u44 44) u64 64),Z2238,Z2238⟩,(R u96 Z3299 96)⟩,⟨⟨(R u4 Z548 4),(R Z4726 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1444 u124 124),(R Z5832 u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2576,(R Z7164 u44 44),Z2576,Z2576⟩,Z3538⟩,⟨⟨(R u65 Z851 65),Z5231,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1741,Z6186,Z1741,Z1741⟩,⟨(R u53 Z2759 53),Z7540,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4254,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1128 u94 94),(R Z5463 u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u48 Z2038 48),Z6526,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2999,(R (R Z7811 u44 44) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4542 u103 103) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1310,Z5681,Z1310,Z1310⟩,⟨Z2320,(R (R Z6843 u44 44) u94 94),Z2320,Z2320⟩,Z3357⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5107,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z5966,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2660,(R Z7282 u64 64),Z2660,Z2660⟩,Z3585⟩,⟨⟨Z922,Z5302,Z922,Z922⟩,⟨(R Z1813 u103 103),Z6262,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2809 53),Z7619,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4326 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1179,Z5502,Z1179,Z1179⟩,⟨(R u57 Z2095 57),(R Z6562 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3041 121),(R Z7843 u44 44),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4633,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1346,(R Z5721 u103 103),Z1346,Z1346⟩,⟨Z2401,(R Z6966 u44 44),Z2401,Z2401⟩,Z3418⟩,⟨⟨Z644,Z5164,Z644,Z644⟩,⟨(R u96 (R u79 Z1589 79) 96),Z6034,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2699,(R (R Z7449 u80 80) u94 94),Z2699,Z2699⟩,Z3633⟩,⟨⟨(R u4 Z973 4),(R Z5337 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),(R Z6342 u80 80),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2866,(R Z7678 u44 44),Z2866,Z2866⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4126,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,Z5403,Z1023,Z1023⟩,⟨Z1937,Z6414,Z1937,Z1937⟩,⟨(R u57 Z2920 57),(R (R Z7754 u44 44) u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4410 u124 124),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u96 Z1228 96),Z5555,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2219,Z6646,Z2219,Z2219⟩,(R Z3234 u64 64)⟩,⟨⟨Z493,Z4696,Z493,Z493⟩,⟨Z1394,Z5803,Z1394,Z1394⟩,⟨(R (R u48 (R Z2475 u44 44) 48) u64 64),Z7098,(R (R u48 (R Z2475 u44 44) 48) u64 64),(R (R u48 (R Z2475 u44 44) 48) u64 64)⟩,Z3491⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z5207,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u65 Z1689 65),Z6134,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2741 117),Z7514,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4194,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,(R Z5443 u103 103),Z1088,Z1088⟩,⟨Z1973,Z6478,Z1973,Z1973⟩,⟨(R u121 Z2944 121),Z7784,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z274 78),Z4509,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 Z1277 121),(R Z5585 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z6710 u64 64),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,Z3321⟩,⟨⟨(R u4 Z560 4),Z5069,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1469,Z5856,Z1469,Z1469⟩,⟨Z2601,(R (R Z7197 u44 44) u80 80),Z2601,Z2601⟩,Z3550⟩,⟨⟨Z887,(R Z5255 u124 124),Z887,Z887⟩,⟨(R Z1762 u106 106),Z6202,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 (R u117 Z2781 117) 126),(R (R Z7560 u44 44) u64 64),(R u126 (R u117 Z2781 117) 126),(R u126 (R u117 Z2781 117) 126)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4272 u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1135,Z5480,Z1135,Z1135⟩,⟨Z2053,(R Z6537 u94 94),Z2053,Z2053⟩,⟨(R u57 Z3003 57),(R (R Z7826 u44 44) u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4552 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1322,Z5693,Z1322,Z1322⟩,⟨(R Z2345 u125 125),Z6857,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3375⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z5127 u103 103),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1568,Z5982,Z1568,Z1568⟩,⟨Z2665,(R (R Z7361 u64 64) u94 94),Z2665,Z2665⟩,Z3593⟩,⟨⟨Z938,(R Z5311 u124 124),Z938,Z938⟩,⟨Z1818,(R Z6298 u80 80),Z1818,Z1818⟩,⟨(R u53 Z2819 53),Z7635,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4350,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1195,(R Z5521 u103 103),Z1195,Z1195⟩,⟨(R u121 Z2126 121),Z6574,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u1 Z401 1),(R Z4637 u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1358,(R Z5727 u103 103),Z1358,Z1358⟩,⟨(R u48 Z2406 48),(R (R Z7000 u64 64) u94 94),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3425⟩,⟨⟨(R u78 Z696 78),Z5171,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1594,Z6054,Z1594,Z1594⟩,⟨(R Z2716 u124 124),(R Z7468 u80 80),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3644⟩,⟨⟨(R u4 Z982 4),Z5355,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),Z6358,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2883 u64 64),(R Z7686 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4142,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1043 53),Z5408,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1948,(R Z6430 u44 44),Z1948,Z1948⟩,⟨(R u57 Z2927 57),(R (R Z7759 u44 44) u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4471 u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),Z5562,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,(R Z6669 u64 64),Z2225,Z2225⟩,Z3247⟩,⟨⟨(R Z518 u15 15),(R Z4709 u124 124),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1415 u32 32),Z5813,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7126,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3500⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z5219 u124 124),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u65 Z1700 65),(R Z6150 u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2747 117),(R Z7521 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4206,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1099,Z5450,Z1099,Z1099⟩,⟨Z1982,(R Z6490 u64 64),Z1982,Z1982⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7795 u64 64),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4518 u103 103),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1288,(R Z5659 u103 103),Z1288,Z1288⟩,⟨(R (R Z2293 u112 112) u124 124),Z6800,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3333⟩,⟨⟨(R u68 Z581 68),Z5082,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5863 u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2611,Z7242,Z2611,Z2611⟩,Z3568⟩,⟨⟨Z903,(R Z5267 u103 103),Z903,Z903⟩,⟨Z1770,Z6226,Z1770,Z1770⟩,⟨(R u117 Z2785 117),(R Z7577 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4294,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1153,(R Z5485 u124 124),Z1153,Z1153⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6545 u94 94),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z3013 57),(R Z7833 u44 44),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4602,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1336 u94 94),Z5698,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u48 (R u42 Z2349 42) 48),(R (R Z6877 u44 44) u64 64),(R u48 (R u42 Z2349 42) 48),(R u48 (R u42 Z2349 42) 48)⟩,Z3384⟩,⟨⟨(R u78 Z632 78),(R Z5135 u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1581 96),Z5994,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2669,(R (R Z7410 u64 64) u80 80),Z2669,Z2669⟩,Z3599⟩,⟨⟨Z952,Z5322,Z952,Z952⟩,⟨(R u4 Z1831 4),(R (R Z6310 u80 80) u94 94),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2833 117),(R (R Z7647 u44 44) u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4368,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1206 u32 32),Z5527,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u42 Z2145 42),(R Z6582 u44 44),(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z422 65),Z4646,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1367,(R Z5739 u103 103),Z1367,Z1367⟩,⟨Z2413,(R Z7028 u44 44),Z2413,Z2413⟩,Z3441⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5182,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u79 Z1598 79),Z6074,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u53 Z2724 53),(R (R Z7478 u64 64) u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3671⟩,⟨⟨(R u4 Z989 4),Z5362,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1881 53),Z6370,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2903,(R Z7695 u94 94),Z2903,Z2903⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4168,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),Z5414,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1954,(R Z6446 u64 64),Z1954,Z1954⟩,⟨(R u121 Z2932 121),(R Z7763 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4490,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1251 57),Z5573,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2234,(R Z6677 u44 44),Z2234,Z2234⟩,(R Z3261 u125 125)⟩,⟨⟨(R u79 Z532 79),Z4717,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u96 Z1425 96),Z5827,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7135 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3527⟩,⟨⟨(R u65 Z840 65),Z5226,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u42 Z1723 42),Z6170,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2753,(R Z7527 u94 94),Z2753,Z2753⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4238,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1124 u94 94),(R Z5456 u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1998,Z6498,Z1998,Z1998⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7806,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨Z334,(R Z4532 u103 103),Z334,Z334⟩,⟨Z1299,Z5674,Z1299,Z1299⟩,⟨Z2310,(R Z6828 u64 64),Z2310,Z2310⟩,Z3351⟩,⟨⟨Z599,Z5094,Z599,Z599⟩,⟨(R Z1499 u125 125),Z5923,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2635,(R Z7264 u64 64),Z2635,Z2635⟩,Z3575⟩,⟨⟨Z914,Z5291,Z914,Z914⟩,⟨Z1793,Z6250,Z1793,Z1793⟩,⟨(R u117 Z2789 117),Z7599,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4304 u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1163,(R Z5496 u124 124),Z1163,Z1163⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6553 u94 94),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z3037 121),Z7837,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4618,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1340 u94 94),Z5704,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2382 126),(R Z6934 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3412⟩,⟨⟨(R u79 Z637 79),(R (R Z5145 u103 103) u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z6010 u44 44),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2680,(R (R Z7433 u64 64) u80 80),Z2680,Z2680⟩,Z3611⟩,⟨⟨Z967,Z5332,Z967,Z967⟩,⟨(R u68 Z1851 68),(R Z6326 u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2845 117),(R Z7672 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4386,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1212,(R Z5534 u103 103),Z1212,Z1212⟩,⟨(R (R u42 Z2159 42) u44 44),Z6602,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z440,Z4678,Z440,Z440⟩,⟨Z1386,(R Z5746 u103 103),Z1386,Z1386⟩,⟨(R u79 Z2440 79),(R Z7036 u64 64),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3469⟩,⟨⟨(R u79 Z744 79),(R Z5187 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u96 Z1650 96),Z6102,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u53 Z2729 53),(R (R (R Z7482 u44 44) u64 64) u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3683⟩,⟨⟨(R u68 Z1004 68),(R Z5372 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),Z6386,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2907,Z7719,Z2907,Z2907⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3885,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),Z5393,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1919 u103 103),Z6406,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u57 Z2914 57),(R Z7746 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z181 1),Z4406,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u96 Z1222 96),Z5551,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2210 u44 44),Z6622,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3211⟩,⟨⟨(R u78 Z472 78),Z4692,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1391,Z5792,Z1391,Z1391⟩,⟨(R u48 Z2458 48),(R Z7090 u44 44),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3479⟩,⟨⟨(R u79 Z749 79),Z5200,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u96 (R (R Z1658 u80 80) u94 94) 96),Z6126,(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u96 (R (R Z1658 u80 80) u94 94) 96)⟩,⟨(R u117 Z2737 117),Z7510,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4186,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,Z5427,Z1076,Z1076⟩,⟨Z1968,Z6470,Z1968,Z1968⟩,⟨(R u121 Z2938 121),(R Z7777 u44 44),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z254 u14 14),Z4500,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1271 121),Z5580,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2239,(R (R Z6687 u44 44) u64 64),Z2239,Z2239⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u4 Z551 4),(R Z4728 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,Z5834,Z1447,Z1447⟩,⟨Z2581,(R (R Z7166 u44 44) u64 64),Z2581,Z2581⟩,Z3540⟩,⟨⟨Z864,(R Z5232 u124 124),Z864,Z864⟩,⟨Z1744,Z6190,Z1744,Z1744⟩,⟨(R u53 Z2760 53),Z7544,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4256,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1129,Z5473,Z1129,Z1129⟩,⟨(R u48 Z2044 48),(R Z6529 u64 64),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z3000 57),(R Z7817 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4544 u103 103) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1313,Z5683,Z1313,Z1313⟩,⟨Z2321,(R Z6846 u94 94),Z2321,Z2321⟩,Z3359⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z5109,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1553,(R Z5970 u80 80),Z1553,Z1553⟩,⟨Z2661,(R (R Z7286 u44 44) u64 64),Z2661,Z2661⟩,Z3586⟩,⟨⟨Z928,Z5303,Z928,Z928⟩,⟨(R Z1814 u103 103),(R Z6274 u44 44),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2810 53),(R Z7622 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4328 u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1181,(R Z5503 u124 124),Z1181,Z1181⟩,⟨(R u121 Z2121 121),(R (R Z6565 u64 64) u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3061,(R Z7844 u44 44),Z3061,Z3061⟩⟩,⟨⟨(R u1 Z395 1),Z4634,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1347,(R (R Z5722 u103 103) u124 124),Z1347,Z1347⟩,⟨(R u48 Z2402 48),Z6976,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3420⟩,⟨⟨(R u78 Z683 78),Z5166,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1590,(R Z6042 u80 80),Z1590,Z1590⟩,⟨(R Z2713 u124 124),(R (R (R Z7452 u64 64) u80 80) u94 94),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3639⟩,⟨⟨(R u4 Z976 4),Z5339,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),(R (R Z6346 u64 64) u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2878,(R Z7679 u44 44),Z2878,Z2878⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4127,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1027 53),Z5404,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1945,Z6418,Z1945,Z1945⟩,⟨(R u57 Z2921 57),(R Z7755 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4412 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1231,Z5558,Z1231,Z1231⟩,⟨Z2220,(R Z6653 u44 44),Z2220,Z2220⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z514 u15 15),(R Z4698 u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1398,Z5806,Z1398,Z1398⟩,⟨(R (R u48 (R Z2477 u44 44) 48) u64 64),(R Z7117 u64 64),(R (R u48 (R Z2477 u44 44) 48) u64 64),(R (R u48 (R Z2477 u44 44) 48) u64 64)⟩,Z3493⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z5214,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u65 Z1692 65),Z6138,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2742 117),Z7516,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4196,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1090,Z5445,Z1090,Z1090⟩,⟨Z1974,Z6482,Z1974,Z1974⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7786 u64 64),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z277,Z4510,Z277,Z277⟩,⟨(R u121 Z1279 121),(R Z5654 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6747 u64 64),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3323⟩,⟨⟨(R u4 Z563 4),Z5072,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1471,(R Z5857 u124 124),Z1471,Z1471⟩,⟨Z2607,(R Z7214 u64 64),Z2607,Z2607⟩,Z3563⟩,⟨⟨Z888,Z5257,Z888,Z888⟩,⟨(R Z1763 u106 106),Z6206,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2782 117),(R Z7566 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4278,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1137,Z5482,Z1137,Z1137⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6538 u94 94),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z3010 57),Z7830,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4590,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1328,Z5694,Z1328,Z1328⟩,⟨(R Z2346 u125 125),Z6861,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3376⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z5129,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1571,Z5986,Z1571,Z1571⟩,⟨Z2666,Z7386,Z2666,Z2666⟩,Z3594⟩,⟨⟨Z940,Z5315,Z940,Z940⟩,⟨(R u4 Z1822 4),(R Z6302 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2820 53),Z7641,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4354,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1198,Z5523,Z1198,Z1198⟩,⟨(R u121 Z2128 121),Z6577,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z4638 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1359,(R Z5728 u103 103),Z1359,Z1359⟩,⟨(R u48 Z2407 48),(R Z7021 u64 64),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3427⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z5178,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u79 Z1595 79),Z6058,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2717 u124 124),(R (R Z7473 u64 64) u80 80),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3647⟩,⟨⟨(R u4 Z984 4),Z5357,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,(R Z6361 u94 94),Z1871,Z1871⟩,⟨(R Z2885 u64 64),(R Z7689 u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4154,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1053 117),(R Z5409 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1949,Z6434,Z1949,Z1949⟩,⟨(R u57 Z2928 57),(R (R Z7760 u44 44) u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4472 u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1244 57),(R Z5563 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2228,(R Z6670 u64 64),Z2228,Z2228⟩,(R Z3258 u125 125)⟩,⟨⟨(R u79 Z525 79),(R Z4710 u124 124),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1419 u32 32),Z5823,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7127 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3501⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z5221,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1706,Z6158,Z1706,Z1706⟩,⟨(R u117 Z2748 117),(R Z7523 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4212 u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1101,(R Z5451 u124 124),Z1101,Z1101⟩,⟨Z1984,(R Z6491 u64 64),Z1984,Z1984⟩,⟨(R u57 Z2950 57),(R Z7796 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4520 u103 103),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1289,(R (R Z5660 u103 103) u124 124),Z1289,Z1289⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z6805 u64 64),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,Z3335⟩,⟨⟨(R u68 Z586 68),(R Z5085 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5865,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2622,(R Z7253 u94 94),Z2622,Z2622⟩,Z3570⟩,⟨⟨Z908,Z5286,Z908,Z908⟩,⟨Z1782,(R Z6234 u80 80),Z1782,Z1782⟩,⟨(R u117 Z2786 117),Z7582,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4298,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1158,Z5487,Z1158,Z1158⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6546 u94 94),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z3014 57),(R Z7834 u44 44),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4606,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1337 u94 94),(R Z5699 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u48 Z2350 48),(R Z6883 u64 64),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3385⟩,⟨⟨(R u78 Z633 78),Z5137,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5998,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2671,(R Z7417 u80 80),Z2671,Z2671⟩,Z3601⟩,⟨⟨Z961,(R Z5324 u124 124),Z961,Z961⟩,⟨(R u4 Z1834 4),(R Z6314 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2834 117),(R Z7650 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4374,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1207 u32 32),Z5528,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u42 Z2154 42),Z6586,(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z424 65),Z4648,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,(R (R Z5740 u103 103) u124 124),Z1369,Z1369⟩,⟨Z2415,(R (R Z7030 u44 44) u64 64),Z2415,Z2415⟩,Z3443⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z5183,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u96 Z1637 96),Z6078,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u53 Z2726 53),(R (R Z7479 u44 44) u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3674⟩,⟨⟨(R u4 Z990 4),(R Z5365 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1885 53),Z6374,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2904,(R (R Z7696 u64 64) u94 94),Z2904,Z2904⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4174,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),(R Z5416 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1961,Z6450,Z1961,Z1961⟩,⟨(R u121 Z2933 121),(R (R Z7765 u64 64) u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z225,Z4492,Z225,Z225⟩,⟨(R u57 Z1254 57),(R Z5574 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2235,(R Z6678 u44 44),Z2235,Z2235⟩,(R Z3263 u125 125)⟩,⟨⟨(R u79 Z538 79),Z4718,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u96 Z1426 96),Z5828,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7136 u64 64) u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3530⟩,⟨⟨(R u65 Z843 65),Z5227,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u42 Z1726 42),(R Z6174 u80 80),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u53 Z2754 53),(R (R Z7530 u64 64) u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4242 u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1125,(R Z5458 u103 103),Z1125,Z1125⟩,⟨Z2030,Z6502,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2977 121) 126),(R Z7807 u64 64),(R u126 (R u121 Z2977 121) 126),(R u126 (R u121 Z2977 121) 126)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4536 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1300,Z5676,Z1300,Z1300⟩,⟨Z2316,Z6831,Z2316,Z2316⟩,Z3352⟩,⟨⟨Z618,Z5096,Z618,Z618⟩,⟨Z1505,Z5954,Z1505,Z1505⟩,⟨Z2639,(R Z7273 u44 44),Z2639,Z2639⟩,Z3577⟩,⟨⟨Z915,Z5298,Z915,Z915⟩,⟨Z1794,(R Z6253 u94 94),Z1794,Z1794⟩,⟨Z2806,(R Z7604 u64 64),Z2806,Z2806⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4310,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1165,Z5498,Z1165,Z1165⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6557 u94 94),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z3038 121),Z7840,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z384 u80 80),Z4620,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1341,(R Z5706 u124 124),Z1341,Z1341⟩,⟨(R u78 Z2383 78),(R Z6940 u80 80),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3413⟩,⟨⟨(R u79 Z638 79),(R Z5147 u103 103),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u96 Z1586 96),Z6018,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2690,(R Z7438 u80 80),Z2690,Z2690⟩,Z3613⟩,⟨⟨Z968,Z5334,Z968,Z968⟩,⟨(R u68 Z1853 68),(R (R Z6329 u44 44) u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2847 117),(R Z7673 u44 44),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4390,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1213 96),(R Z5537 u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u42 Z2161 42),Z6606,(R u42 Z2161 42),(R u42 Z2161 42)⟩,(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨⟨(R u42 Z450 42),Z4680,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1387,(R (R Z5747 u103 103) u124 124),Z1387,Z1387⟩,⟨(R u79 Z2443 79),(R Z7048 u44 44),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3470⟩,⟨⟨(R u79 Z745 79),Z5189,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z6110 u80 80),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R u53 Z2731 53),Z7499,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3684⟩,⟨⟨(R u68 Z1006 68),Z5384,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1905 117),Z6390,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2908,(R Z7722 u64 64),Z2908,Z2908⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3886,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1015 68),(R Z5394 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,(R Z6409 u94 94),Z1924,Z1924⟩,⟨(R u57 Z2916 57),(R (R Z7747 u64 64) u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z186 1),Z4407,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1223 96),Z5553,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2212 u44 44),(R Z6626 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z478 78),Z4694,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1392,(R Z5793 u124 124),Z1392,Z1392⟩,⟨(R u48 Z2463 48),Z7093,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3488⟩,⟨⟨(R u79 Z750 79),Z5202,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1659,(R Z6129 u94 94),Z1659,Z1659⟩,⟨(R u117 Z2738 117),(R Z7511 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4188,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,(R Z5428 u124 124),Z1079,Z1079⟩,⟨Z1971,(R Z6473 u44 44),Z1971,Z1971⟩,⟨(R u121 Z2942 121),(R Z7781 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4502 u124 124),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 Z1274 121),(R Z5581 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2240,Z6702,Z2240,Z2240⟩,Z3317⟩,⟨⟨(R u4 Z554 4),Z5065,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1448,(R Z5836 u124 124),Z1448,Z1448⟩,⟨Z2582,(R Z7172 u64 64),Z2582,Z2582⟩,Z3546⟩,⟨⟨Z882,Z5234,Z882,Z882⟩,⟨(R Z1760 u106 106),(R Z6193 u94 94),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2763 53),(R Z7545 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4258,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1131,Z5475,Z1131,Z1131⟩,⟨Z2046,(R Z6530 u64 64),Z2046,Z2046⟩,⟨(R u57 Z3001 57),(R Z7822 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4550 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1316,(R Z5684 u124 124),Z1316,Z1316⟩,⟨(R Z2342 u125 125),(R (R Z6847 u64 64) u94 94),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3372⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5112 u124 124),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1564,Z5974,Z1564,Z1564⟩,⟨Z2662,(R Z7301 u80 80),Z2662,Z2662⟩,Z3589⟩,⟨⟨Z932,(R Z5304 u124 124),Z932,Z932⟩,⟨Z1815,Z6286,Z1815,Z1815⟩,⟨(R u53 Z2817 53),(R Z7632 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4334,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1182,Z5505,Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R (R Z6566 u64 64) u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z7845 u44 44) u64 64),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4635,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1348,(R Z5724 u103 103),Z1348,Z1348⟩,⟨(R u48 Z2403 48),(R Z6981 u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3422⟩,⟨⟨(R u78 Z685 78),Z5168,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u79 Z1591 79),Z6046,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2714 u124 124),(R (R Z7460 u64 64) u80 80),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3641⟩,⟨⟨(R u4 Z978 4),(R Z5352 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),Z6350,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2880 u64 64),(R (R Z7681 u44 44) u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4130,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1032 53),(R Z5405 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1946,Z6422,Z1946,Z1946⟩,⟨(R u57 Z2922 57),(R Z7757 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4418,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1235,Z5560,Z1235,Z1235⟩,⟨Z2222,(R Z6654 u44 44),Z2222,Z2222⟩,Z3237⟩,⟨⟨(R Z515 u15 15),(R Z4700 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1403,Z5807,Z1403,Z1403⟩,⟨Z2507,Z7120,Z2507,Z2507⟩,Z3495⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z5216,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u65 Z1694 65),Z6142,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2744 117),(R Z7517 u44 44),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4198,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,Z5446,Z1093,Z1093⟩,⟨Z1975,Z6486,Z1975,Z1975⟩,⟨Z2946,(R Z7788 u44 44),Z2946,Z2946⟩⟩,⟨⟨Z281,Z4511,Z281,Z281⟩,⟨(R u121 Z1280 121),(R Z5655 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R Z6788 u44 44) u80 80),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3325⟩,⟨⟨(R u68 Z574 68),Z5076,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1472,Z5859,Z1472,Z1472⟩,⟨Z2608,Z7221,Z2608,Z2608⟩,Z3564⟩,⟨⟨Z895,(R Z5260 u103 103),Z895,Z895⟩,⟨(R Z1764 u106 106),Z6210,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2783 117),Z7567,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4282,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1146,Z5483,Z1146,Z1146⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6541 u94 94),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z3011 57),(R Z7831 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4592,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1330,(R Z5695 u124 124),Z1330,Z1330⟩,⟨(R Z2347 u125 125),(R Z6874 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3378⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z5130,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5989 u94 94),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2667,(R (R Z7391 u44 44) u64 64),Z2667,Z2667⟩,Z3595⟩,⟨⟨Z941,Z5319,Z941,Z941⟩,⟨(R u4 Z1825 4),(R Z6306 u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2821 53),(R Z7642 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4358 u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1203 u32 32),Z5524,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2131 u106 106),Z6578,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4639 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1363,(R (R Z5729 u103 103) u124 124),Z1363,Z1363⟩,⟨(R u48 Z2409 48),Z7023,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3428⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z5179,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u79 Z1596 79),(R Z6061 u94 94),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R Z2718 u124 124),(R (R Z7474 u44 44) u80 80),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3649⟩,⟨⟨(R u4 Z986 4),Z5359,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),(R Z6362 u94 94),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2891,(R Z7691 u94 94),Z2891,Z2891⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4158,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),Z5411,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1950,Z6438,Z1950,Z1950⟩,⟨(R u57 Z2929 57),(R (R Z7761 u44 44) u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4478,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1248 57),Z5565,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,(R Z6673 u44 44),Z2230,Z2230⟩,(R Z3259 u125 125)⟩,⟨⟨(R u79 Z526 79),(R Z4711 u124 124),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1420 u32 32),Z5824,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7131 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3503⟩,⟨⟨(R u1 Z814 1),Z5223,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z6162,Z1712,Z1712⟩,⟨(R u117 Z2751 117),(R Z7525 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4224,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1114,Z5453,Z1114,Z1114⟩,⟨Z1986,(R Z6493 u94 94),Z1986,Z1986⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7803 u44 44),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4522 u103 103),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1291,(R Z5662 u103 103),Z1291,Z1291⟩,⟨Z2295,Z6818,Z2295,Z2295⟩,Z3337⟩,⟨⟨(R u68 Z587 68),Z5087,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5867 u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2623,(R (R Z7256 u64 64) u94 94),Z2623,Z2623⟩,Z3572⟩,⟨⟨Z911,Z5288,Z911,Z911⟩,⟨Z1787,Z6238,Z1787,Z1787⟩,⟨(R u126 (R u117 Z2787 117) 126),Z7586,(R u126 (R u117 Z2787 117) 126),(R u126 (R u117 Z2787 117) 126)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4300,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1160,Z5494,Z1160,Z1160⟩,⟨(R Z2082 u112 112),(R (R Z6549 u44 44) u94 94),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3015 57),(R Z7835 u44 44),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4610 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1338,Z5701,Z1338,Z1338⟩,⟨(R u42 Z2353 42),Z6888,(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3386⟩,⟨⟨(R u78 Z634 78),(R Z5140 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1583 96),Z6002,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2677,(R Z7428 u80 80),Z2677,Z2677⟩,Z3602⟩,⟨⟨Z964,Z5326,Z964,Z964⟩,⟨(R u4 Z1837 4),(R Z6318 u80 80),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2836 117),(R (R Z7651 u64 64) u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4378 u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1208 u32 32),(R Z5529 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R u42 Z2157 42) u44 44),Z6594,(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,(R u126 Z3196 126)⟩,⟨⟨(R u65 Z428 65),Z4674,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R Z5742 u103 103),Z1373,Z1373⟩,⟨Z2418,Z7034,Z2418,Z2418⟩,Z3445⟩,⟨⟨(R u79 Z742 79),(R Z5184 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 Z1639 96),(R Z6082 u44 44),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u53 Z2727 53),(R (R Z7480 u44 44) u80 80),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3675⟩,⟨⟨(R u68 Z999 68),(R Z5369 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1888 53),Z6378,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2905,Z7699,Z2905,Z2905⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4176,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1065 117),Z5419,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1963,(R Z6453 u94 94),Z1963,Z1963⟩,⟨(R u121 Z2934 121),(R (R Z7767 u64 64) u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z228,Z4494,Z228,Z228⟩,⟨(R u121 Z1265 121),Z5576,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2236,(R Z6682 u44 44),Z2236,Z2236⟩,(R u126 Z3292 126)⟩,⟨⟨Z543,Z4719,Z543,Z543⟩,⟨(R u96 Z1431 96),(R Z5829 u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7151 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3531⟩,⟨⟨(R u65 Z845 65),Z5229,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u42 Z1729 42),Z6178,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u53 Z2756 53),Z7535,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3739⟩⟩,⟨⟨⟨Z88,Z4250,Z88,Z88⟩,⟨(R Z1126 u94 94),(R Z5460 u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u48 Z2032 48),Z6510,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u126 (R u121 Z2979 121) 126),(R Z7809 u44 44),(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4538 u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1302,(R Z5677 u124 124),Z1302,Z1302⟩,⟨Z2318,(R Z6840 u94 94),Z2318,Z2318⟩,Z3353⟩,⟨⟨Z619,Z5101,Z619,Z619⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),Z5958,(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨Z2649,(R Z7277 u64 64),Z2649,Z2649⟩,Z3582⟩,⟨⟨Z916,Z5299,Z916,Z916⟩,⟨Z1799,(R Z6254 u94 94),Z1799,Z1799⟩,⟨(R u53 Z2807 53),(R Z7613 u44 44),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4312,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1177,Z5499,Z1177,Z1177⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z6558 u94 94),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z3039 121),(R Z7841 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z387,Z4626,Z387,Z387⟩,⟨Z1342,(R Z5717 u103 103),Z1342,Z1342⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z6945 u64 64) u80 80),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3415⟩,⟨⟨(R u79 Z640 79),Z5157,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z6022,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2693,(R (R Z7447 u80 80) u94 94),Z2693,Z2693⟩,Z3620⟩,⟨⟨Z969,Z5335,Z969,Z969⟩,⟨(R u68 Z1854 68),(R (R Z6330 u44 44) u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2859,Z7674,Z2859,Z2859⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4398,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1217 96),(R Z5538 u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R u42 Z2162 42) u44 44),(R Z6610 u44 44),(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,(R u126 (R (R Z3207 u94 94) u125 125) 126)⟩,⟨⟨(R u42 Z456 42),(R Z4682 u124 124),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1388,(R Z5749 u103 103),Z1388,Z1388⟩,⟨(R u79 Z2446 79),(R (R Z7077 u44 44) u80 80),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3471⟩,⟨⟨(R u79 Z746 79),(R Z5191 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),Z6114,(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨(R u53 Z2732 53),(R Z7500 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3690⟩,⟨⟨(R u68 Z1008 68),Z5386,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),Z6394,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2909,(R Z7733 u94 94),Z2909,Z2909⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4122,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1016 68),Z5396,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1935,(R Z6410 u94 94),Z1935,Z1935⟩,⟨(R u57 Z2917 57),(R (R Z7753 u64 64) u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z187 1),Z4408,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u96 Z1226 96),Z5554,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2213 u44 44),(R Z6634 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z490 u106 106),Z4695,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1393,Z5795,Z1393,Z1393⟩,⟨(R u48 Z2469 48),(R Z7094 u64 64),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3489⟩,⟨⟨(R u79 Z751 79),(R Z5205 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u1 Z1663 1),(R Z6130 u94 94),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2740 117),(R Z7512 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4190,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1087,Z5430,Z1087,Z1087⟩,⟨Z1972,(R Z6474 u44 44),Z1972,Z1972⟩,⟨(R u121 Z2943 121),(R Z7782 u44 44),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4504 u124 124),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1276 121),Z5583,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2241,(R Z6706 u64 64),Z2241,Z2241⟩,Z3319⟩,⟨⟨(R u4 Z557 4),Z5067,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1450,Z5853,Z1450,Z1450⟩,⟨Z2585,(R Z7196 u80 80),Z2585,Z2585⟩,Z3548⟩,⟨⟨Z885,Z5249,Z885,Z885⟩,⟨Z1761,(R Z6194 u94 94),Z1761,Z1761⟩,⟨(R u117 Z2780 117),(R Z7556 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4266,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1134,Z5476,Z1134,Z1134⟩,⟨(R u48 Z2050 48),(R Z6534 u94 94),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z3002 57),(R Z7824 u44 44),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4551 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1317,Z5686,Z1317,Z1317⟩,⟨(R Z2344 u125 125),(R Z6855 u64 64),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3373⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z5114,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1566,Z5978,Z1566,Z1566⟩,⟨Z2663,(R Z7342 u64 64),Z2663,Z2663⟩,Z3591⟩,⟨⟨Z935,(R Z5307 u124 124),Z935,Z935⟩,⟨(R Z1816 u103 103),(R Z6294 u80 80),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2818 53),(R Z7633 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3805⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4346,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1186,(R Z5507 u124 124),Z1186,Z1186⟩,⟨(R u121 Z2125 121),Z6570,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3074 u64 64),(R (R Z7847 u44 44) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4636,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1349,(R Z5726 u103 103),Z1349,Z1349⟩,⟨(R u48 Z2404 48),(R Z6997 u94 94),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3424⟩,⟨⟨(R u78 Z687 78),(R Z5169 u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u79 Z1593 79),Z6050,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2715,(R Z7462 u80 80),Z2715,Z2715⟩,Z3642⟩,⟨⟨(R u4 Z980 4),Z5354,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),Z6354,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2881 u64 64),(R Z7684 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4134,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1038 53),Z5407,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1947,Z6426,Z1947,Z1947⟩,⟨(R u57 Z2926 57),(R (R Z7758 u64 64) u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4470 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1239 57),Z5561,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,Z6666,Z2224,Z2224⟩,Z3245⟩,⟨⟨Z517,Z4708,Z517,Z517⟩,⟨Z1404,(R Z5811 u124 124),Z1404,Z1404⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7122,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3498⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z5218,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u65 Z1698 65),Z6146,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2745 117),Z7520,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4200,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1098,Z5448,Z1098,Z1098⟩,⟨Z1976,(R Z6489 u64 64),Z1976,Z1976⟩,⟨(R u57 Z2948 57),(R (R Z7790 u44 44) u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z302 u15 15),Z4512,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1282,(R Z5657 u103 103),Z1282,Z1282⟩,⟨(R (R Z2292 u106 106) u124 124),Z6795,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3331⟩,⟨⟨(R u68 Z580 68),Z5080,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1473,(R Z5861 u124 124),Z1473,Z1473⟩,⟨Z2609,(R Z7237 u64 64),Z2609,Z2609⟩,Z3566⟩,⟨⟨Z901,(R (R Z5265 u103 103) u124 124),Z901,Z901⟩,⟨Z1765,(R Z6214 u44 44),Z1765,Z1765⟩,⟨(R u126 (R u117 Z2784 117) 126),Z7576,(R u126 (R u117 Z2784 117) 126),(R u126 (R u117 Z2784 117) 126)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4290,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1151,Z5484,Z1151,Z1151⟩,⟨(R Z2079 u103 103),(R Z6542 u94 94),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z3012 57),(R Z7832 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4598,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1335 u94 94),Z5697,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2348,(R Z6875 u44 44),Z2348,Z2348⟩,Z3382⟩,⟨⟨(R u78 Z631 78),Z5132,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1580 96),(R Z5990 u94 94),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2668,(R Z7405 u80 80),Z2668,Z2668⟩,Z3596⟩,⟨⟨Z942,Z5321,Z942,Z942⟩,⟨(R u4 Z1828 4),(R (R Z6309 u80 80) u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2822 53),(R Z7644 u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4366,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1205,Z5526,Z1205,Z1205⟩,⟨(R u42 Z2141 42),(R Z6581 u44 44),(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z421 65),(R Z4640 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1364,(R Z5731 u103 103),Z1364,Z1364⟩,⟨Z2412,(R Z7026 u64 64),Z2412,Z2412⟩,Z3430⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R Z5180 u124 124),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1597,Z6070,Z1597,Z1597⟩,⟨(R u53 Z2722 53),(R Z7477 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3651⟩,⟨⟨(R u4 Z987 4),(R Z5360 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1879 53),Z6366,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2902,(R (R Z7692 u44 44) u94 94),Z2902,Z2902⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4166,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1058 117),(R Z5412 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1952,Z6442,Z1952,Z1952⟩,⟨(R u121 Z2930 121),(R (R (R Z7762 u44 44) u64 64) u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4484,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1250 57),Z5572,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2233,(R Z6674 u44 44),Z2233,Z2233⟩,(R Z3260 u125 125)⟩,⟨⟨(R u79 Z531 79),(R Z4712 u124 124),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u96 Z1421 96),(R Z5825 u124 124),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7132 u44 44) u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3505⟩,⟨⟨Z833,(R Z5224 u103 103),Z833,Z833⟩,⟨(R u42 Z1720 42),(R Z6166 u64 64),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7526 u44 44) u94 94),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4230,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1123 u94 94),(R Z5455 u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1995,(R Z6494 u94 94),Z1995,Z1995⟩,⟨(R u57 Z2955 57),Z7804,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4524 u103 103),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1296,Z5672,Z1296,Z1296⟩,⟨Z2299,Z6827,Z2299,Z2299⟩,Z3341⟩,⟨⟨(R u68 Z592 68),Z5090,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5870 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2634,Z7259,Z2634,Z2634⟩,Z3574⟩,⟨⟨Z913,(R Z5289 u124 124),Z913,Z913⟩,⟨Z1789,Z6242,Z1789,Z1789⟩,⟨(R u126 (R u117 Z2788 117) 126),(R (R Z7596 u64 64) u94 94),(R u126 (R u117 Z2788 117) 126),(R u126 (R u117 Z2788 117) 126)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4302 u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1161,Z5495,Z1161,Z1161⟩,⟨Z2083,(R (R Z6550 u44 44) u94 94),Z2083,Z2083⟩,⟨(R u121 Z3036 121),(R (R Z7836 u44 44) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4612 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1339 u94 94),(R Z5702 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u48 (R u42 Z2359 42) 48),Z6892,(R u48 (R u42 Z2359 42) 48),(R u48 (R u42 Z2359 42) 48)⟩,Z3388⟩,⟨⟨(R u78 Z635 78),(R Z5142 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1584 96),Z6006,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2678,(R (R Z7429 u44 44) u80 80),Z2678,Z2678⟩,Z3603⟩,⟨⟨Z966,Z5328,Z966,Z966⟩,⟨(R u68 Z1848 68),(R Z6322 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2843 117),(R Z7659 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4380 u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1210 96),Z5531,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R u42 Z2158 42) u44 44),(R Z6598 u64 64),(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,(R u126 Z3198 126)⟩,⟨⟨Z436,Z4676,Z436,Z436⟩,⟨Z1375,(R Z5743 u103 103),Z1375,Z1375⟩,⟨Z2439,(R Z7035 u64 64),Z2439,Z2439⟩,Z3446⟩,⟨⟨(R u79 Z743 79),Z5186,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u96 Z1641 96),Z6094,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u53 Z2728 53),(R (R Z7481 u44 44) u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3677⟩,⟨⟨(R u68 Z1002 68),(R (R Z5370 u103 103) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1891 53),(R Z6382 u44 44),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2906,(R Z7717 u64 64),Z2906,Z2906⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4178 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),Z5423,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,(R Z6454 u94 94),Z1965,Z1965⟩,⟨(R u121 Z2936 121),(R (R Z7768 u64 64) u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z249 u14 14),Z4497,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1268 121),Z5577,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2237,(R (R Z6685 u44 44) u64 64),Z2237,Z2237⟩,(R u126 (R u96 Z3294 96) 126)⟩,⟨⟨Z546,Z4720,Z546,Z546⟩,⟨(R u96 Z1432 96),Z5831,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2560,Z7161,Z2560,Z2560⟩,Z3534⟩,⟨⟨(R u65 Z849 65),Z5230,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,Z6182,Z1735,Z1735⟩,⟨(R u53 Z2757 53),(R Z7538 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4252,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1127 u94 94),(R (R Z5461 u103 103) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2033,(R Z6514 u44 44),Z2033,Z2033⟩,⟨(R u121 Z2981 121),(R Z7810 u44 44),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4540 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1305,Z5679,Z1305,Z1305⟩,⟨Z2319,(R Z6842 u94 94),Z2319,Z2319⟩,Z3355⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5103,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),Z5962,(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,⟨Z2658,Z7279,Z2658,Z2658⟩,Z3583⟩,⟨⟨Z917,(R Z5300 u124 124),Z917,Z917⟩,⟨Z1805,Z6258,Z1805,Z1805⟩,⟨(R u53 Z2808 53),(R Z7617 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4316,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1178,(R Z5500 u124 124),Z1178,Z1178⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z6561 u94 94),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z3040 121),(R Z7842 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4628,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1344,(R Z5719 u103 103),Z1344,Z1344⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6958 u64 64),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3417⟩,⟨⟨(R u79 Z641 79),Z5159,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u96 Z1588 96),(R Z6026 u64 64),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2698,(R (R (R Z7448 u44 44) u80 80) u94 94),Z2698,Z2698⟩,Z3632⟩,⟨⟨Z970,Z5336,Z970,Z970⟩,⟨(R u68 Z1857 68),(R Z6334 u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2865,(R Z7677 u64 64),Z2865,Z2865⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4402,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1219 96),(R (R Z5539 u103 103) u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2189,Z6614,Z2189,Z2189⟩,(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩,⟨⟨(R Z461 u14 14),(R Z4684 u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1389,(R (R Z5751 u103 103) u124 124),Z1389,Z1389⟩,⟨(R (R Z2448 u103 103) u112 112),Z7087,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3472⟩,⟨⟨(R u79 Z747 79),Z5194,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z6118,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R u53 Z2735 53),Z7501,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3691⟩,⟨⟨(R u68 Z1010 68),(R Z5387 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1914 117),(R Z6398 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2910,(R Z7737 u94 94),Z2910,Z2910⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25643 ok25643)
