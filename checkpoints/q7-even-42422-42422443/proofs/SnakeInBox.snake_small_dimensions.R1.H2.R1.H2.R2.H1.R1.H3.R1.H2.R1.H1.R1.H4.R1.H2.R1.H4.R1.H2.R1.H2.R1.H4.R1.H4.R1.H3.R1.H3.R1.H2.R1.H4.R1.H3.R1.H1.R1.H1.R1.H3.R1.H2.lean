import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s27540 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441023) (lf 140748628738080) (lf 90117)) (node (lf 11879653543) (lf 8486340038001930223660) (lf 11879653543) (lf 11879653543)) (node (lf 6107619411) (lf 1026922977944174650) (lf 6107619411) (lf 6107619411)) (node (lf 2056439) (lf 124807320944700) (lf 2056439) (lf 2056439))) (node (node (lf 1253521) (lf 12080701530) (lf 1153029267886997542) (lf 1253521)) (node (lf 96218744414351) (lf 95665833558062) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825607806998102042) (lf 131948912312410) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020088513050675347516) (lf 738667307118886924) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10403111059) (lf 9060433996) (lf 10403111059) (lf 10403111059)) (node (lf 33539064422427) (lf 1144016572014116922) (lf 33539064422427) (lf 33539064422427)) (node (lf 66528037642341) (lf 76972458213388) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326231) (lf 7674701296663068655630) (lf 3326231) (lf 3326231))) (node (node (lf 158331889188880) (lf 1117018060839911524) (lf 158331889188880) (lf 158331889188880)) (node (lf 5436416071) (lf 117654187327542) (lf 5436416071) (lf 5436416071)) (node (lf 8389500973) (lf 124805575901216) (lf 8389500973) (lf 8389500973)) (node (lf 3359063) (lf 972891874627551252) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1138823) (lf 94566926254124) (lf 122052099407904) (lf 1138823)) (node (lf 12550791339) (lf 963864886579478572) (lf 12550791339) (lf 12550791339)) (node (lf 1761367) (lf 1144031961552699468) (lf 1761367) (lf 1761367)) (node (lf 2040053) (lf 140750239850558) (lf 2040053) (lf 2040053))) (node (node (lf 13624254603) (lf 8926101558) (lf 118753161871416) (lf 13624254603)) (node (lf 11215841098488869093392) (lf 95665833738286) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1585320401457315872) (lf 136347764326490) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 9445881521099734106302) (lf 8191147079233580695564) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14429659287) (lf 139646903238732) (lf 14429659287) (lf 14429659287)) (node (lf 34638576148527) (lf 12080382042) (lf 34638576148527) (lf 34638576148527)) (node (lf 132506789388489) (lf 1022424877082640398) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227943) (lf 792718200033984532) (lf 3227943) (lf 3227943))) (node (node (lf 1351717) (lf 1117024657909678192) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 136347495694390) (lf 14564335817) (lf 14564335817)) (node (lf 16175194287) (lf 17180680224) (lf 16175194287) (lf 16175194287)) (node (lf 3408225) (lf 140747554947094) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1155205) (lf 1144008872412823596) (lf 140751447654432) (lf 1155205)) (node (lf 97318390292645) (lf 9150611975841031946284) (lf 97318390292645) (lf 97318390292645)) (node (lf 118211661586583) (lf 1144039658134208588) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114800375) (lf 1044959922079203408) (lf 17114800375) (lf 17114800375))) (node (node (lf 1215980696489771014) (lf 8926494774) (lf 140750642249788) (lf 1215980696489771014)) (node (lf 1466419) (lf 1116988373153349678) (lf 1466419) (lf 1466419)) (node (lf 107598678076773038304280612) (lf 1144050653250650208) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3482023) (lf 78069352267790) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 1144031961552699399) (lf 1269787) (lf 1269787)) (node (lf 17181425840) (lf 125356406177892) (lf 17181425840) (lf 17181425840)) (node (lf 909411) (lf 118753900298260) (lf 909411) (lf 909411)) (node (lf 3211577) (lf 936838887815544852) (lf 3211577) (lf 3211577))) (node (node (lf 8412526037914533249156) (lf 783720896786710572) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124497688531337228) (lf 1144050653250650166) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507191877809) (lf 1022413883576811558) (lf 132507191877809) (lf 132507191877809)) (node (lf 3457387) (lf 7674701301061115166742) (lf 3457387) (lf 3457387)))) (node (node (node (lf 598023) (lf 1080959577141149742) (lf 8560226089090658467876) (lf 598023)) (node (lf 26941189316623) (lf 963869287981432878) (lf 26941189316623) (lf 26941189316623)) (node (lf 12691900403601495359512) (lf 1117010363385905238) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905641238745) (lf 675616911396077580) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3288604689) (lf 1035930177802911802) (lf 1153043563148984382) (lf 3288604689)) (node (lf 34638441930775) (lf 12080332854) (lf 34638441930775) (lf 34638441930775)) (node (lf 128108608413863) (lf 9372063008604333998182) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162383) (lf 882783596853854222) (lf 3162383) (lf 3162383))) (node (node (lf 10403111055) (lf 125353251864672) (lf 10403111055) (lf 10403111055)) (node (lf 1026930679425286276) (lf 1026922976333217846) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958059) (lf 140754333909014) (lf 1958059) (lf 1958059)) (node (lf 3195205) (lf 118753161838612) (lf 3195205) (lf 3195205))) (node (node (lf 8486285992611741450374) (lf 98967590240300) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978771065127054) (lf 963872583160873018) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 974965) (lf 1022425978875985968) (lf 974965) (lf 974965)) (node (lf 3408249) (lf 140747823579162) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 155655) (lf 9060139013) (lf 972874282441244704) (lf 155655)) (node (lf 15637815465) (lf 94564040409132) (lf 15637815465) (lf 15637815465)) (node (lf 1761491) (lf 1035930177198932026) (lf 1761491) (lf 1761491)) (node (lf 2056419) (lf 114355853721660) (lf 2056419) (lf 2056419))) (node (node (lf 1646745) (lf 126455917879398) (lf 1153049059096592422) (lf 1646745)) (node (lf 8781505959783715651750) (lf 837765194242801710) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 69825498701911) (lf 1035953265466703962) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089087) (lf 882782497342226444) (lf 2089087) (lf 2089087))) (node (node (lf 14161240211) (lf 125351037075463) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 125356405981260) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66527500738601) (lf 1022431474018287628) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178785) (lf 1153040261392826382) (lf 3178785) (lf 3178785))) (node (node (lf 1297089471455625232) (lf 1144039658134208517) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5973286981) (lf 1117010363385823286) (lf 5973286981) (lf 5973286981)) (node (lf 15906676909) (lf 6644236320) (lf 15906676909) (lf 15906676909)) (node (lf 3211609) (lf 999917870841004052) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1204363) (lf 1035922479140667399) (lf 999903577189629984) (lf 1204363)) (node (lf 6862972516324592599178) (lf 1080958476085837868) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48934106488855) (lf 131948912263244) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007221) (lf 1022435875822960708) (lf 2007221) (lf 2007221))) (node (node (lf 11476885643) (lf 117656804573238) (lf 140750776483896) (lf 11476885643)) (node (lf 132503030849709) (lf 9150548926545760272430) (lf 132503030849709) (lf 132503030849709)) (node (lf 827491) (lf 1080989262411497568) (lf 827491) (lf 827491)) (node (lf 141304358969585) (lf 140746884087820) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1677910037) (lf 117656670437462) (lf 1677910037) (lf 1677910037)) (node (lf 12819325103) (lf 136351522422874) (lf 12819325103) (lf 12819325103)) (node (lf 136905372803273) (lf 140752723230734) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457325) (lf 96760244731924) (lf 3457325) (lf 3457325))) (node (node (lf 10773348921001831055364) (lf 1144046255204073479) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5167996995) (lf 1080989262411497526) (lf 5167996995) (lf 5167996995)) (node (lf 2089199) (lf 1022413883442593828) (lf 2089199) (lf 2089199)) (node (lf 3391845) (lf 7305658333195195957270) (lf 3391845) (lf 3391845)))) (node (node (node (lf 122887) (lf 95666437718062) (lf 140753058463776) (lf 122887)) (node (lf 130304007577765) (lf 9150620983040286703660) (lf 130304007577765) (lf 130304007577765)) (node (lf 8191327264458147414166) (lf 1117024657037197388) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783959) (lf 1022439175700070488) (lf 17114783959) (lf 17114783959))) (node (node (lf 11745239183) (lf 139647037456438) (lf 140751447654460) (lf 11745239183)) (node (lf 12148170915) (lf 9371972905825460846638) (lf 12148170915) (lf 12148170915)) (node (lf 128108474179749) (lf 1035953266943115364) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178761) (lf 1044913185855012878) (lf 3178761) (lf 3178761))) (node (node (lf 1270064574753816586) (lf 125353251864666) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 13356277955) (lf 126455917805670) (lf 13356277955) (lf 13356277955)) (node (lf 811083) (lf 1022401787874983958) (lf 811083) (lf 811083)) (node (lf 3359035) (lf 936839987327189012) (lf 3359035) (lf 3359035))) (node (node (lf 30239724216359) (lf 8412499018511429255212) (lf 30239724216359) (lf 30239724216359)) (node (lf 14966988999) (lf 102261024456762) (lf 14966988999) (lf 14966988999)) (node (lf 141303419347121) (lf 1022421580158320678) (lf 141303419347121) (lf 141303419347121)) (node (lf 3375473) (lf 8191246163922941165590) (lf 3375473) (lf 3375473)))) (node (node (node (lf 598041) (lf 95666572329006) (lf 7969786164642314584102) (lf 598041)) (node (lf 61026049777679) (lf 1035926882019491886) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564384921) (lf 9150611998930776129622) (lf 14564384921) (lf 14564384921)) (node (lf 1153058410315284696) (lf 76969572204556) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 11879456911) (lf 1080966172666970119) (lf 1153035866970128452) (lf 11879456911)) (node (lf 93696104730989123407855654) (lf 131953475846198) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8781695141208057757862) (lf 1144046255204171888) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326223) (lf 1044913185855111182) (lf 3326223) (lf 3326223))) (node (node (lf 14966546575) (lf 131950455947360) (lf 14966546575) (lf 14966546575)) (node (lf 98531217821732469624815622) (lf 102262903357494) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056363) (lf 1022413882771505178) (lf 2056363) (lf 2056363)) (node (lf 3162439) (lf 118753161871380) (lf 3162439) (lf 3162439))) (node (node (lf 1384489) (lf 963864884029079596) (lf 1384489) (lf 1384489)) (node (lf 62128917192781) (lf 1080966172667232314) (lf 62128917192781) (lf 62128917192781)) (node (lf 974947) (lf 1044959919931719728) (lf 974947) (lf 974947)) (node (lf 3187075) (lf 882795691481792544) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 98967589584903) (lf 107756703383584) (lf 286731)) (node (lf 3154468899) (lf 1080958476085723180) (lf 3154468899) (lf 3154468899)) (node (lf 14430134419) (lf 9372026955618059157562) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 122052435230780) (lf 1859763) (lf 1859763))) (node (node (lf 1006739467) (lf 136351522529400) (lf 972874282441343024) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 8855274920576303972398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827031) (lf 1144039658134208602) (lf 1827031) (lf 1827031)) (node (lf 14093884496544902529086) (lf 7231862344203410636812) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 151734014066692) (lf 131950321729612) (lf 151734014066692) (lf 151734014066692)) (node (lf 1126004372998078618) (lf 12080611404) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 108807751488355205353373736) (lf 140754333827084) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326241) (lf 792716001010696212) (lf 3326241) (lf 3326241))) (node (node (lf 87650737709102135901454371) (lf 1117019159478976519) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7047159881) (lf 125351037190198) (lf 7047159881) (lf 7047159881)) (node (lf 8523751535) (lf 104460248924192) (lf 8523751535) (lf 8523751535)) (node (lf 3359067) (lf 1153006177068728342) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597587) (lf 1116987274514333740) (lf 1044942872669356064) (lf 1597587)) (node (lf 33538124898317) (lf 1026915279752134700) (lf 33538124898317) (lf 33538124898317)) (node (lf 103367511432038939215151126) (lf 125351037239372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 140754334285892) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887652990688889487364) (lf 9060483126) (lf 140751447654456) (lf 9887652990688889487364)) (node (lf 16174686383) (lf 1026916379263713326) (lf 16174686383) (lf 16174686383)) (node (lf 1876195) (lf 1080990361923141728) (lf 1876195) (lf 1876195)) (node (lf 141304291852528) (lf 8560289126291302236172) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 2214797333) (lf 1035945571099918422) (lf 2214797333) (lf 2214797333)) (node (lf 17114325167) (lf 126455917625440) (lf 17114325167) (lf 17114325167)) (node (lf 8855486620552901755048) (lf 124805710135316) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522863) (lf 107756703186964) (lf 3522863) (lf 3522863))) (node (node (lf 125905692565667) (lf 1144050653250650117) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663171) (lf 1080990361923141686) (lf 1663171) (lf 1663171)) (node (lf 62129454063665) (lf 1022421580024102948) (lf 62129454063665) (lf 62129454063665)) (node (lf 3408231) (lf 792716001547780118) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1171591) (lf 963865983540641799) (lf 8560081973902582349860) (lf 1171591)) (node (lf 1062946280693907620) (lf 1080958476891324460) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076798001593970114710) (lf 1144050653250650188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 140752723886174) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1187857) (lf 963872583899070522) (lf 140753058463804) (lf 1187857)) (node (lf 837768498751226002) (lf 9150666020136072118318) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9003056068993060733092) (lf 9372026978707803340900) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293449) (lf 675618013457858574) (lf 3293449) (lf 3293449))) (node (node (lf 1269899) (lf 131950455947354) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 1144046258828066928) (lf 1613893) (lf 1613893)) (node (lf 1958125) (lf 82470016352278) (lf 1958125) (lf 1958125)) (node (lf 3522875) (lf 882802288551657492) (lf 3522875) (lf 3522875))) (node (node (lf 56628540137507) (lf 837768498280611884) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040730767) (lf 1116994970222952506) (lf 16040730767) (lf 16040730767)) (node (lf 132506789224625) (lf 1022439172344627238) (lf 132506789224625) (lf 132506789224625)) (node (lf 3482023) (lf 1153035863883120662) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1187975) (lf 102266662068282) (lf 1044926379994841126) (lf 1187975)) (node (lf 91277957943850287122137102) (lf 1144013273076580398) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16711884953) (lf 1035945570361720918) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 140746883760140) (lf 2056315) (lf 2056315))) (node (node (lf 14027202705) (lf 1116994971229945914) (lf 8560262136579375169606) (lf 14027202705)) (node (lf 66524279136281) (lf 102266661601338) (lf 66524279136281) (lf 66524279136281)) (node (lf 62129454243941) (lf 1022395190134030348) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277077) (lf 1153012773601722382) (lf 3277077) (lf 3277077))) (node (node (lf 14966841495) (lf 8926494816) (lf 14966841495) (lf 14966841495)) (node (lf 127008023060679) (lf 6443073590) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194661) (lf 1022424877887946778) (lf 7584194661) (lf 7584194661)) (node (lf 3342663) (lf 1044939574134423572) (lf 3342663) (lf 3342663))) (node (node (lf 7046766631) (lf 1035922479140749356) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192721) (lf 1026922976333529146) (lf 62128917192721) (lf 62128917192721)) (node (lf 811059) (lf 15234203704) (lf 811059) (lf 811059)) (node (lf 3416479) (lf 91263223513120) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94563100622855) (lf 127550328602656) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 963864884297777196) (lf 11611234467) (lf 11611234467)) (node (lf 1777861) (lf 117653784674380) (lf 1777861) (lf 1777861)) (node (lf 8389599349) (lf 17181925436) (lf 8389599349) (lf 8389599349))) (node (node (lf 5033385995) (lf 12080611335) (lf 8560226095687728234544) (lf 5033385995)) (node (lf 62125695688749) (lf 963865983540887598) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332690018337) (lf 1144040757645852762) (lf 53332690018337) (lf 53332690018337)) (node (lf 141304358953183) (lf 1153011673955860492) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10256632912558071889926) (lf 136348502523980) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 68723570860077) (lf 1026938374865059926) (lf 68723570860077) (lf 68723570860077)) (node (lf 132506789404873) (lf 1022408384407977998) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227941) (lf 972859988789870612) (lf 3227941) (lf 3227941))) (node (node (lf 11476983971) (lf 1144040757645852677) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 8322236470) (lf 15638012103) (lf 15638012103)) (node (lf 8523735087) (lf 124808529051680) (lf 8523735087) (lf 8523735087)) (node (lf 3490139) (lf 936831191234117654) (lf 3490139) (lf 3490139)))) (node (node (node (lf 106501) (lf 94566321848327) (lf 1044943972181000224) (lf 106501)) (node (lf 33538124849165) (lf 94566322274348) (lf 33538124849165) (lf 33538124849165)) (node (lf 135804653084887) (lf 139646433230924) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800631) (lf 1044959921408114758) (lf 8523800631) (lf 8523800631))) (node (node (lf 11610988683) (lf 131950455947318) (lf 882809985133166652) (lf 11610988683)) (node (lf 16174686381) (lf 95665833852974) (lf 16174686381) (lf 16174686381)) (node (lf 1876069) (lf 1117024657037197408) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 693632409685622798) (lf 3260675) (lf 3260675))) (node (node (lf 5972959257) (lf 1117010364392734806) (lf 5972959257) (lf 5972959257)) (node (lf 17114325167) (lf 139650057355360) (lf 17114325167) (lf 17114325167)) (node (lf 909421) (lf 107758783856660) (lf 909421) (lf 909421)) (node (lf 3309873) (lf 122052099178516) (lf 3309873) (lf 3309873))) (node (node (lf 125906229469349) (lf 139646903238780) (lf 125906229469349) (lf 125906229469349)) (node (lf 12249124497688531386436) (lf 1117024657037197366) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312604388730732592) (lf 1022439172210409508) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3309929) (lf 140747555143702) (lf 3309929) (lf 3309929)))) (node (node (node (lf 57349) (lf 95666572099630) (lf 855774093315112996) (lf 57349)) (node (lf 1062946280693858444) (lf 1144008871808827436) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287348761) (lf 117656066408534) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872496543862660726840) (lf 639588115048153100) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5435957263) (lf 102263641866298) (lf 8560226103384309628990) (lf 5435957263)) (node (lf 134152566751396) (lf 9372062977818008420398) (lf 134152566751396) (lf 134152566751396)) (node (lf 108203214782563847118798918) (lf 9150666050922397696102) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244301) (lf 747675606019473422) (lf 3244301) (lf 3244301))) (node (node (lf 12550627475) (lf 8926494810) (lf 12550627475) (lf 12550627475)) (node (lf 11953940561512800755716) (lf 102259682132022) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1941675) (lf 1022435872735952918) (lf 1941675) (lf 1941675)) (node (lf 3309885) (lf 1044931877552914452) (lf 3309885) (lf 3309885))) (node (node (lf 88859811120682653817520134) (lf 1026919682630516780) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071978771065159878) (lf 963872581281824826) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8892402629997261095088) (lf 124806381371440) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3473779) (lf 792718200034033690) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1187973) (lf 12080218119) (lf 7969849215037097885734) (lf 1187973)) (node (lf 97318524477583) (lf 95663954509870) (lf 97318524477583) (lf 97318524477583)) (node (lf 12765696389844703002698) (lf 1117010363654537302) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1007675) (lf 7674521151578461880332) (lf 1007675) (lf 1007675))) (node (node (lf 1812111379) (lf 102263642095674) (lf 1153049061915164752) (lf 1812111379)) (node (lf 1405189058262794264) (lf 1026922981702271034) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 62129454243913) (lf 1022407284762116108) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211543) (lf 936826793187803150) (lf 3211543) (lf 3211543))) (node (node (lf 122058542629014) (lf 1035953267681312868) (lf 122058542629014) (lf 122058542629014)) (node (lf 15503909063) (lf 136347495530550) (lf 15503909063) (lf 15503909063)) (node (lf 8389501029) (lf 1022439171539320858) (lf 8389501029) (lf 8389501029)) (node (lf 3244369) (lf 1044942872669356052) (lf 3244369) (lf 3244369))) (node (node (lf 3825606697) (lf 1144008871808253996) (lf 3825606697) (lf 3825606697)) (node (lf 16174948553) (lf 102262903668794) (lf 16174948553) (lf 16174948553)) (node (lf 2056437) (lf 124809065988152) (lf 2056437) (lf 2056437)) (node (lf 3539325) (lf 936839987327189024) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 155653) (lf 3473791) (lf 96760781733920) (lf 155653)) (node (lf 15637749927) (lf 837764097012875308) (lf 15637749927) (lf 15637749927)) (node (lf 6107586627) (lf 9371972912422530613306) (lf 6107586627) (lf 6107586627)) (node (lf 2023651) (lf 107758783856700) (lf 2023651) (lf 2023651))) (node (node (lf 1384593) (lf 12080381959) (lf 8560226090190170095654) (lf 1384593)) (node (lf 105015105872015) (lf 1144009971319881774) (lf 105015105872015) (lf 105015105872015)) (node (lf 1826911) (lf 136347495694426) (lf 1826911) (lf 1826911)) (node (lf 1711436586065756220) (lf 747674506507845644) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12013723795) (lf 8926265420) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115739) (lf 117659824472140) (lf 34638576115739) (lf 34638576115739)) (node (lf 62129454227529) (lf 124803965485068) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162395) (lf 1153029266276384782) (lf 3162395) (lf 3162395))) (node (node (lf 1297089471455625232) (lf 1117018060974129252) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5973286983) (lf 1026938369496236086) (lf 5973286983) (lf 5973286983)) (node (lf 7315497005) (lf 124805710135328) (lf 7315497005) (lf 7315497005)) (node (lf 3408215) (lf 999913472794427412) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1204359) (lf 1026915281966759980) (lf 17180360736) (lf 1204359)) (node (lf 11745452171) (lf 94564443177004) (lf 11745452171) (lf 11745452171)) (node (lf 48934106587207) (lf 6443188300) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712114357) (lf 140752723623998) (lf 16712114357) (lf 16712114357))) (node (node (lf 10403045515) (lf 9060319286) (lf 17180360760) (lf 10403045515)) (node (lf 91882494582086001678942224) (lf 1144009971320061998) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1585320401457250336) (lf 1144050653250650202) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 9445881521099733975230) (lf 936825693676175372) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14429642899) (lf 139647037456460) (lf 14429642899) (lf 14429642899)) (node (lf 69823216705591) (lf 125356405981274) (lf 69823216705591) (lf 69823216705591)) (node (lf 132506789388457) (lf 1022425976594284558) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260711) (lf 1044919782924828692) (lf 3260711) (lf 3260711))) (node (node (lf 55528357404707) (lf 1117024658043895920) (lf 55528357404707) (lf 55528357404707)) (node (lf 15638077641) (lf 8322285622) (lf 15638077641) (lf 15638077641)) (node (lf 17114718439) (lf 17181728800) (lf 17114718439) (lf 17114718439)) (node (lf 3440993) (lf 7674584207470803320854) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1351813) (lf 98967724531758) (lf 1044953867785797664) (lf 1351813)) (node (lf 97318390292621) (lf 1026915281362780204) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609976533143) (lf 1080990361923141708) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130791) (lf 140751447810128) (lf 16712130791) (lf 16712130791))) (node (node (lf 9961448974183116652550) (lf 8321941511) (lf 140750776483900) (lf 9961448974183116652550)) (node (lf 3959873587) (lf 95665833902126) (lf 3959873587) (lf 3959873587)) (node (lf 107598678058756990325784612) (lf 139646433460320) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3514795) (lf 855761998686879758) (lf 3514795) (lf 3514795))) (node (node (lf 50031738707987) (lf 1144031962157006934) (lf 50031738707987) (lf 50031738707987)) (node (lf 2097328) (lf 1144039661758300260) (lf 2097328) (lf 2097328)) (node (lf 1007727) (lf 124809065988116) (lf 1007727) (lf 1007727)) (node (lf 3227961) (lf 1044925280483049492) (lf 3227961) (lf 3227961))) (node (node (lf 8412526040113556504708) (lf 6862972516317008347180) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027415751) (lf 139646433460278) (lf 14027415751) (lf 14027415751)) (node (lf 132507057856721) (lf 124805710282790) (lf 132507057856721) (lf 132507057856721)) (node (lf 3506539) (lf 8191210135125922136086) (lf 3506539) (lf 3506539)))) (node (node (node (lf 204817) (lf 1116988374160179246) (lf 1153035864822644772) (lf 204817)) (node (lf 34637904994319) (lf 98967724179502) (lf 34637904994319) (lf 34637904994319)) (node (lf 12691900407449987383320) (lf 117656066457686) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141303956185305) (lf 76967961591820) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5436088337) (lf 1035930175722176519) (lf 1153049060707205182) (lf 5436088337)) (node (lf 31339772698647) (lf 12080382006) (lf 31339772698647) (lf 31339772698647)) (node (lf 135805189808295) (lf 1144040757646032998) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211535) (lf 936826793187606542) (lf 3211535) (lf 3211535))) (node (node (lf 12819062935) (lf 126452763508832) (lf 12819062935) (lf 12819062935)) (node (lf 1630279) (lf 1035930175722176566) (lf 1630279) (lf 1630279)) (node (lf 1859787) (lf 124804904779802) (lf 1859787) (lf 1859787)) (node (lf 3227973) (lf 127550328602644) (lf 3227973) (lf 3227973))) (node (node (lf 1035920284480454790) (lf 1144013272942362668) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1071978770662473870) (lf 9371909862027747311674) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 958563) (lf 1022431476434206768) (lf 958563) (lf 958563)) (node (lf 3424633) (lf 140747823611930) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286727) (lf 9060319237) (lf 999895880608120864) (lf 286727)) (node (lf 1400875) (lf 94564443062316) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 9371981919621785370682) (lf 1728707) (lf 1728707)) (node (lf 2056403) (lf 124808529051708) (lf 2056403) (lf 2056403))) (node (node (lf 1646761) (lf 126455917625351) (lf 936845484885475376) (lf 1646761)) (node (lf 8781442908838841073806) (lf 837765194645454894) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 69825364451415) (lf 1080989262411497562) (lf 69825364451415) (lf 69825364451415)) (node (lf 69826975096895) (lf 936825693675978764) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 945853788618670227) (lf 125353386082380) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 94905178115550791936065562) (lf 126455917625420) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66528037642313) (lf 1022435872064864268) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211553) (lf 1153043559927758862) (lf 3211553) (lf 3211553))) (node (node (lf 1297089471455625232) (lf 1144039658134208519) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047028805) (lf 117656066375734) (lf 7047028805) (lf 7047028805)) (node (lf 131957302001836) (lf 15234170912) (lf 131957302001836) (lf 131957302001836)) (node (lf 3227993) (lf 140751984590868) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1335435) (lf 1080958477495304236) (lf 1044939574134423584) (lf 1335435)) (node (lf 1417261) (lf 1116987273641672748) (lf 1417261) (lf 1417261)) (node (lf 52232641470535) (lf 136347495645260) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023543) (lf 1022439174357893188) (lf 2023543) (lf 2023543))) (node (node (lf 13624369291) (lf 8926216246) (lf 972891874627551288) (lf 13624369291)) (node (lf 11879702697) (lf 963865986091106350) (lf 11879702697) (lf 11879702697)) (node (lf 843875) (lf 1117018059967332448) (lf 843875) (lf 843875)) (node (lf 17249067257) (lf 1153030365653811212) (lf 17249067257) (lf 17249067257))) (node (node (lf 2214797335) (lf 117656804655190) (lf 2214797335) (lf 2214797335)) (node (lf 1564859) (lf 12080611418) (lf 1564859) (lf 1564859)) (node (lf 136905372803241) (lf 140754333843470) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408175) (lf 3758358548) (lf 3408175) (lf 3408175))) (node (node (lf 10773348923200854310916) (lf 1144046255808168048) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6107537483) (lf 1117018059967332406) (lf 6107537483) (lf 6107537483)) (node (lf 17114718383) (lf 124805576065060) (lf 17114718383) (lf 17114718383)) (node (lf 3424613) (lf 7674593214670058078230) (lf 3424613) (lf 3424613)))) (node (node (node (lf 188423) (lf 95666571935790) (lf 1153012775078117412) (lf 188423)) (node (lf 130304007577741) (lf 1035922480617537580) (lf 130304007577741) (lf 130304007577741)) (node (lf 9076798002144061571222) (lf 131949717749836) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 1044959922616074328) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187983) (lf 102263507484730) (lf 999917870841004092) (lf 1187983)) (node (lf 12148170899) (lf 8855473078959908634670) (lf 12148170899) (lf 12148170899)) (node (lf 130307497435301) (lf 9371981942711529554020) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211529) (lf 140747017977870) (lf 3211529) (lf 3211529))) (node (node (lf 1270064576834265106) (lf 125353386082394) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 13624713411) (lf 1144040761269928038) (lf 13624713411) (lf 13624713411)) (node (lf 811051) (lf 124804636344342) (lf 811051) (lf 811051)) (node (lf 3391803) (lf 1044926379994693652) (lf 3391803) (lf 3391803))) (node (node (lf 56628003282983) (lf 783720901484331052) (lf 56628003282983) (lf 56628003282983)) (node (lf 16040730823) (lf 1026922976333365306) (lf 16040730823) (lf 16040730823)) (node (lf 132507057660081) (lf 1022424878693253158) (lf 132507057660081) (lf 132507057660081)) (node (lf 3408241) (lf 1153030366324899862) (lf 3408241) (lf 3408241)))) (node (node (node (lf 598057) (lf 1144009971790233646) (lf 8191147093527231856678) (lf 598057)) (node (lf 91277957943850287122169894) (lf 1080962878293278766) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 136903762043081) (lf 9371972927815693402198) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531563521933528) (lf 882782497342128140) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14026940559) (lf 1080966174210916410) (lf 7969930297422576746566) (lf 14026940559)) (node (lf 93696104730989123407855638) (lf 136351522422838) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076843046387410583718) (lf 1144050653250683000) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178773) (lf 140747018076174) (lf 3178773) (lf 3178773))) (node (node (lf 14966841499) (lf 136348368306272) (lf 14966841499) (lf 14966841499)) (node (lf 12027736550504451858438) (lf 1144016568389681206) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1663147) (lf 124804904976410) (lf 1663147) (lf 1663147)) (node (lf 3211591) (lf 127550328635412) (lf 3211591) (lf 3211591))) (node (node (lf 2751782949) (lf 94564040228908) (lf 2751782949) (lf 2751782949)) (node (lf 53331750395921) (lf 1116994970223067194) (lf 53331750395921) (lf 53331750395921)) (node (lf 974931) (lf 140752723509296) (lf 974931) (lf 974931)) (node (lf 3219847) (lf 1044925280483049504) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548875) (lf 94566925910060) (lf 114354578456608) (lf 548875)) (node (lf 3959808043) (lf 1116987273641558060) (lf 3959808043) (lf 3959808043)) (node (lf 1777875) (lf 1116994970491748410) (lf 1777875) (lf 1777875)) (node (lf 1728691) (lf 127550328954940) (lf 1728691) (lf 1728691))) (node (node (lf 1812045835) (lf 136351522422791) (lf 140749300006960) (lf 1812045835)) (node (lf 1450033) (lf 9150422825756193669166) (lf 1450033) (lf 1450033)) (node (lf 17114587351) (lf 1080990361923141722) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902398014) (lf 7305649320498383061004) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 151734215417860) (lf 131948912148487) (lf 151734215417860) (lf 151734215417860)) (node (lf 1126004372998013082) (lf 139650057355340) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 132506789404901) (lf 1022399588314824718) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391779) (lf 82467130359828) (lf 3391779) (lf 3391779))) (node (node (lf 11208532131) (lf 1117019160485757030) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 126450683035702) (lf 13490512069) (lf 13490512069)) (node (lf 7584210991) (lf 124807320944672) (lf 7584210991) (lf 7584210991)) (node (lf 3391835) (lf 792716001010778134) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597603) (lf 1116987273641295879) (lf 140750642249760) (lf 1597603)) (node (lf 33538393350181) (lf 1035922479141093420) (lf 33538393350181) (lf 33538393350181)) (node (lf 103367511405016791359471638) (lf 131948912312396) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147447) (lf 1022431477910601798) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887797105876965343236) (lf 125353251864630) (lf 999917870841004088) (lf 9887797105876965343236)) (node (lf 132503030849681) (lf 1035923578652672046) (lf 132503030849681) (lf 132503030849681)) (node (lf 1892579) (lf 1117019159478976608) (lf 1892579) (lf 1892579)) (node (lf 3162371) (lf 1153043559793541132) (lf 3162371) (lf 3162371))) (node (node (lf 3825410069) (lf 1080981567239487574) (lf 3825410069) (lf 3825410069)) (node (lf 2089151) (lf 131953475846240) (lf 2089151) (lf 2089151)) (node (lf 9150634525732254580904) (lf 124806381305876) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211569) (lf 108856349032468) (lf 3211569) (lf 3211569))) (node (node (lf 125906229436579) (lf 1144050653250650119) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663115) (lf 1117019159478976566) (lf 1663115) (lf 1663115)) (node (lf 13577312605488510992464) (lf 1022424878559035428) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3424615) (lf 8191147084731138834454) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1237127) (lf 963865986829303854) (lf 936838887815708708) (lf 1237127)) (node (lf 8707655931444491223180) (lf 9372026947921477763116) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1777753) (lf 139646433460300) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 140754334498910) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1140973581) (lf 102263507599418) (lf 1153030369009254462) (lf 1140973581)) (node (lf 12148162724) (lf 1080959576402952238) (lf 12148162724) (lf 12148162724)) (node (lf 9003074083391570215076) (lf 1117018060235931748) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326217) (lf 7674521152677973508110) (lf 3326217) (lf 3326217))) (node (node (lf 1532059) (lf 136348368306266) (lf 1532059) (lf 1532059)) (node (lf 55530505183301) (lf 136351522455672) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941731) (lf 1022424877619511318) (lf 1941731) (lf 1941731)) (node (lf 3178813) (lf 936845484885409812) (lf 3178813) (lf 3178813))) (node (node (lf 56628540203047) (lf 98967589847084) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624729743) (lf 102262903504954) (lf 13624729743) (lf 13624729743)) (node (lf 141303419117745) (lf 1044959919260631078) (lf 141303419117745) (lf 141303419117745)) (node (lf 3359091) (lf 8191327228716233981974) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1253511) (lf 102266661453831) (lf 972868784883204134) (lf 1253511)) (node (lf 91277957943849737030778894) (lf 95662612332590) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1117012018962432152) (lf 9150666042126304673878) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1024123) (lf 675616912067182604) (lf 1024123) (lf 1024123))) (node (node (lf 936845489248256140) (lf 102262903357445) (lf 8560262142076933308496) (lf 936845489248256140)) (node (lf 1405154423445192728) (lf 963872586918969402) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 66527500755045) (lf 124803965157388) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293461) (lf 7674638246268285353998) (lf 3293461) (lf 3293461))) (node (node (lf 14966841487) (lf 9060712544) (lf 14966841487) (lf 14966841487)) (node (lf 14430036163) (lf 125351037075510) (lf 14430036163) (lf 14430036163)) (node (lf 8389533805) (lf 1022425977399590938) (lf 8389533805) (lf 8389533805)) (node (lf 3375437) (lf 140750239547412) (lf 3375437) (lf 3375437))) (node (node (lf 3288670245) (lf 1080958476085542956) (lf 3288670245) (lf 3288670245)) (node (lf 12396644407632368042000) (lf 1035930175722487866) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 679987) (lf 124807723647032) (lf 679987) (lf 679987)) (node (lf 3441021) (lf 855775192826560544) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204357) (lf 94567060308012) (lf 17180327968) (lf 1204357)) (node (lf 12550774955) (lf 963864884700430380) (lf 12550774955) (lf 12550774955)) (node (lf 2007257) (lf 1080981565829988428) (lf 2007257) (lf 2007257)) (node (lf 8121131109) (lf 1022431477373730878) (lf 8121131109) (lf 8121131109))) (node (node (lf 9597722763) (lf 12080701564) (lf 1153035865627951152) (lf 9597722763)) (node (lf 62125695688721) (lf 95663552036910) (lf 62125695688721) (lf 62125695688721)) (node (lf 53332689952801) (lf 1117024657037197402) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358887647) (lf 8560036924712169029644) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10256777027746147745798) (lf 8322121733) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 173726931304492) (lf 1080981570393604182) (lf 173726931304492) (lf 173726931304492)) (node (lf 136904835915977) (lf 1022413881966198798) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260709) (lf 1044917583901540372) (lf 3260709) (lf 3260709))) (node (node (lf 12013854883) (lf 1144040758115811430) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 139646433181750) (lf 14027399365) (lf 14027399365)) (node (lf 16175194343) (lf 124809065988128) (lf 16175194343) (lf 16175194343)) (node (lf 3162463) (lf 972859988789952534) (lf 3162463) (lf 3162463)))) (node (node (node (lf 172037) (lf 94567060701228) (lf 140750776483872) (lf 172037)) (node (lf 59927477723173) (lf 1144008871808598060) (lf 59927477723173) (lf 59927477723173)) (node (lf 122610110881943) (lf 1080989262411497548) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798679) (lf 140754334302278) (lf 7986798679) (lf 7986798679))) (node (node (lf 11611021453) (lf 136348368306230) (lf 936853181466918972) (lf 11611021453)) (node (lf 16174686377) (lf 1144009971320176686) (lf 16174686377) (lf 16174686377)) (node (lf 57731139018789) (lf 131949717749856) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293443) (lf 78067473219598) (lf 3293443) (lf 3293443))) (node (node (lf 5973155865) (lf 117656670666838) (lf 5973155865) (lf 5973155865)) (node (lf 17248542897) (lf 1035953270701211748) (lf 17248542897) (lf 17248542897)) (node (lf 893027) (lf 124807723646996) (lf 893027) (lf 893027)) (node (lf 3424567) (lf 127550328406036) (lf 3424567) (lf 3424567))) (node (node (lf 125906229502117) (lf 139646433460231) (lf 125906229502117) (lf 125906229502117)) (node (lf 12248998395249496195084) (lf 131949717749814) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507192074417) (lf 1044959919126413348) (lf 132507192074417) (lf 132507192074417)) (node (lf 3359083) (lf 972859988790181910) (lf 3359083) (lf 3359083)))) (node (node (node (lf 139271) (lf 1026916381478387758) (lf 140748494700580) (lf 139271)) (node (lf 1433647) (lf 98967723884590) (lf 1433647) (lf 1433647)) (node (lf 66526963769417) (lf 1144031961552732246) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956299993) (lf 6493893502061884063756) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 2214731789) (lf 1026922978548154426) (lf 1153035866567475262) (lf 2214731789)) (node (lf 134152566751396) (lf 1144009971320455214) (lf 134152566751396) (lf 134152566751396)) (node (lf 108203214782563847118798886) (lf 1080990362728530022) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260685) (lf 792711602964267022) (lf 3260685) (lf 3260685))) (node (node (lf 12550627467) (lf 8322236423) (lf 12550627467) (lf 12550627467)) (node (lf 13490495683) (lf 963872580610506806) (lf 13490495683) (lf 13490495683)) (node (lf 1958115) (lf 1022439171270885398) (lf 1958115) (lf 1958115)) (node (lf 3350935) (lf 140749299908628) (lf 3350935) (lf 3350935))) (node (node (lf 127004935774371) (lf 1035926881885274156) (lf 127004935774371) (lf 127004935774371)) (node (lf 999913480043151502) (lf 8486466146488078221370) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9445818464107209818288) (lf 96763667513392) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3506547) (lf 140747823382554) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1253509) (lf 12080701516) (lf 8191210143922015158310) (lf 1253509)) (node (lf 131403519221927) (lf 1035923578652377134) (lf 131403519221927) (lf 131403519221927)) (node (lf 12765696389844703002650) (lf 9372062999808240975958) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2089211) (lf 8191029985643268849676) (lf 2089211) (lf 2089211))) (node (node (lf 1812127763) (lf 1144016568994218042) (lf 8560289168072744091736) (lf 1812127763)) (node (lf 1531963) (lf 1080966177230815290) (lf 1531963) (lf 1531963)) (node (lf 62129454243881) (lf 1022408384273760268) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227927) (lf 140747018272782) (lf 3227927) (lf 3227927))) (node (node (lf 122058542629006) (lf 1080989263820882020) (lf 122058542629006) (lf 122058542629006)) (node (lf 8486466154191170060422) (lf 8322121782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693645) (lf 1044959918455324698) (lf 7315693645) (lf 7315693645)) (node (lf 3260753) (lf 140750642249748) (lf 3260753) (lf 3260753))) (node (node (lf 7046832169) (lf 837764093791649836) (lf 7046832169) (lf 7046832169)) (node (lf 16174948497) (lf 1144016568389992506) (lf 16174948497) (lf 16174948497)) (node (lf 2007267) (lf 127558583386168) (lf 2007267) (lf 2007267)) (node (lf 3359103) (lf 972868784883023904) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 548869) (lf 3506559) (lf 882802288551657504) (lf 548869)) (node (lf 11879653541) (lf 9371783753541599313964) (lf 11879653541) (lf 11879653541)) (node (lf 6107586579) (lf 8855473085556978401338) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 124807723647036) (lf 2023635) (lf 2023635))) (node (node (lf 1646737) (lf 125356406251620) (lf 1153035864956862502) (lf 1646737)) (node (lf 131403384938639) (lf 837765193303277614) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332690034775) (lf 8322285658) (lf 53332690034775) (lf 53332690034775)) (node (lf 1711436586065690684) (lf 792710503452639244) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14161207443) (lf 9060483148) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 12080332876) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 62129454227497) (lf 1022424876948422668) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244315) (lf 1153030365788028942) (lf 3244315) (lf 3244315))) (node (node (lf 158336117121048) (lf 125352647884805) (lf 158336117121048) (lf 158336117121048)) (node (lf 7047028807) (lf 1035945568885194806) (lf 7047028807) (lf 7047028807)) (node (lf 16175177957) (lf 96763667415072) (lf 16175177957) (lf 16175177957)) (node (lf 3424599) (lf 1044949469739221012) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335431) (lf 1026915279751708679) (lf 936853181466918944) (lf 1335431)) (node (lf 12550758563) (lf 1026915279752085548) (lf 12550758563) (lf 12550758563)) (node (lf 52232775721031) (lf 125351037190220) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007269) (lf 1022425980218163268) (lf 2007269) (lf 2007269))) (node (node (lf 11476787339) (lf 117653515976709) (lf 936853181466918968) (lf 11476787339)) (node (lf 11216124826914660876304) (lf 963865983809404974) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1585320401054597152) (lf 139646433460314) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 9445881521099197104318) (lf 140746884055052) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 963853893275631750) (lf 117656670388310) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216705583) (lf 126455917625434) (lf 69823216705583) (lf 69823216705583)) (node (lf 136904835899593) (lf 1022431474152505358) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309863) (lf 140747823333396) (lf 3309863) (lf 3309863))) (node (node (lf 10773096719422698307588) (lf 131950321827952) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15638143177) (lf 139646433230902) (lf 15638143177) (lf 15638143177)) (node (lf 1958119) (lf 17181925408) (lf 1958119) (lf 1958119)) (node (lf 3490145) (lf 8191093041535610290198) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1613957) (lf 95666571755566) (lf 140751984590880) (lf 1613957)) (node (lf 95119232770189) (lf 9371972904725949218860) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804116066455) (lf 126452159529036) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 140752723771472) (lf 16712130775) (lf 16712130775))) (node (node (lf 1215997189231337478) (lf 9060712502) (lf 972891874627551292) (lf 1215997189231337478)) (node (lf 3691405347) (lf 1144009971320225838) (lf 3691405347) (lf 3691405347)) (node (lf 130307766132933) (lf 8855473108646722584676) (lf 130307766132933) (lf 130307766132933)) (node (lf 3547567) (lf 882783596853755918) (lf 3547567) (lf 3547567))) (node (node (lf 50031738707979) (lf 8926265434) (lf 50031738707979) (lf 50031738707979)) (node (lf 1597507) (lf 1080990366486626406) (lf 1597507) (lf 1597507)) (node (lf 909387) (lf 127558583386132) (lf 909387) (lf 909387)) (node (lf 3277113) (lf 140748494503956) (lf 3277113) (lf 3277113))) (node (node (lf 8412526040113757855876) (lf 783720898263105580) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14966989003) (lf 963872580610654266) (lf 14966989003) (lf 14966989003)) (node (lf 132507057856689) (lf 91266109374502) (lf 132507057856689) (lf 132507057856689)) (node (lf 3539307) (lf 1153025968278323222) (lf 3539307) (lf 3539307)))) (node (node (node (lf 335889) (lf 95665833492485) (lf 1153043561404153892) (lf 335889)) (node (lf 25841409253391) (lf 98967724228654) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564384969) (lf 1144031961552781398) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812360920) (lf 738667307118788620) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5436219409) (lf 1035930177937129530) (lf 8560181070686570725444) (lf 5436219409)) (node (lf 34638307680279) (lf 125356405981238) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076870068535266394310) (lf 1117024657305698416) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244303) (lf 972855590743441422) (lf 3244303) (lf 3244303))) (node (node (lf 14966546583) (lf 126452897726560) (lf 14966546583) (lf 14966546583)) (node (lf 12027664485213765386246) (lf 1080966172666970166) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1859755) (lf 1022407285701640218) (lf 1859755) (lf 1859755)) (node (lf 3260741) (lf 17180327956) (lf 3260741) (lf 3260741))) (node (node (lf 1035923583082487942) (lf 837764092583657516) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1712209) (lf 102261024571450) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 1022435874480783408) (lf 958547) (lf 958547)) (node (lf 3449251) (lf 1153035864151556122) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548871) (lf 139647037456389) (lf 1044931877552914464) (lf 548871)) (node (lf 3154485291) (lf 1026915279751970860) (lf 3154485291) (lf 3154485291)) (node (lf 1728659) (lf 9150666026733141884986) (lf 1728659) (lf 1728659)) (node (lf 2056371) (lf 138002668585020) (lf 2056371) (lf 2056371))) (node (node (lf 7379454317793767374980) (lf 131953476018288) (lf 999895880608186416) (lf 7379454317793767374980)) (node (lf 8781505959783715651726) (lf 8412553062806469427246) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1576329145255452758) (lf 1117018059967332442) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 69826438225983) (lf 1044912086343483404) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1243006692703223812) (lf 126452763508812) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 94905178124557991190806554) (lf 131953475846220) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66528037642281) (lf 1022439170599796748) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244321) (lf 1153049057485979662) (lf 3244321) (lf 3244321))) (node (node (lf 1335331) (lf 1144039658738401380) (lf 1335331) (lf 1335331)) (node (lf 5973352521) (lf 1144031961552699446) (lf 5973352521) (lf 5973352521)) (node (lf 1957999) (lf 6644269088) (lf 1957999) (lf 1957999)) (node (lf 3277145) (lf 140753058463764) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597579) (lf 1080958476085460999) (lf 891820483057057824) (lf 1597579)) (node (lf 33538124898341) (lf 94566322225196) (lf 33538124898341) (lf 33538124898341)) (node (lf 52232641372183) (lf 8322236492) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523817079) (lf 1044959921273897028) (lf 8523817079) (lf 8523817079))) (node (node (lf 7453250302387237781643) (lf 9060433974) (lf 999913472794427448) (lf 7453250302387237781643)) (node (lf 132503030849705) (lf 9371909855430677545006) (lf 132503030849705) (lf 132503030849705)) (node (lf 811075) (lf 125352647884896) (lf 811075) (lf 811075)) (node (lf 17249067249) (lf 8560226075896518934540) (lf 17249067249) (lf 17249067249))) (node (node (lf 3825410071) (lf 1026938371710943318) (lf 3825410071) (lf 3825410071)) (node (lf 17114325179) (lf 139650057355354) (lf 17114325179) (lf 17114325179)) (node (lf 9150666052579048063176) (lf 15233974292) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440943) (lf 4026794004) (lf 3440943) (lf 3440943))) (node (node (lf 10773348923201055662084) (lf 136348368339064) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 5167996939) (lf 125352647884854) (lf 5167996939) (lf 5167996939)) (node (lf 1958063) (lf 90166597746724) (lf 1958063) (lf 1958063)) (node (lf 3457381) (lf 8191102048734865047574) (lf 3457381) (lf 3457381)))) (node (node (node (lf 319495) (lf 963865983540641797) (lf 792723698129174564) (lf 319495)) (node (lf 130303739076749) (lf 9371981911925203976236) (lf 130303739076749) (lf 130303739076749)) (node (lf 9076770979996205891734) (lf 1144046255204073548) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2039929) (lf 140754334449752) (lf 2039929) (lf 2039929))) (node (node (lf 1171595) (lf 102263641702458) (lf 140751984590908) (lf 1171595)) (node (lf 12550824099) (lf 1035923580129165358) (lf 12550824099) (lf 12550824099)) (node (lf 9003074085041039229124) (lf 9150666049822886068324) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227913) (lf 675618011578810382) (lf 3227913) (lf 3227913))) (node (node (lf 1270064576834265098) (lf 126452897726554) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 14161600707) (lf 1117024661063794800) (lf 14161600707) (lf 14161600707)) (node (lf 614443) (lf 1022413882503069718) (lf 614443) (lf 614443)) (node (lf 3440955) (lf 140748628738068) (lf 3440955) (lf 3440955))) (node (node (lf 56628540153895) (lf 9371729710346070769708) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027382927) (lf 1035930175722324026) (lf 14027382927) (lf 14027382927)) (node (lf 141303419314385) (lf 1022425978204897318) (lf 141303419314385) (lf 141303419314385)) (node (lf 3441009) (lf 8191291199919214952470) (lf 3441009) (lf 3441009)))) (node (node (node (lf 79791760605869320014184452) (lf 1144009971924451374) (lf 8560081975002093977638) (lf 79791760605869320014184452)) (node (lf 91277957880799342247591950) (lf 1116991675312308270) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 136903762043033) (lf 8855473100950141190230) (lf 136903762043033) (lf 136903762043033)) (node (lf 1153058410315186392) (lf 936825693675880460) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 11879456909) (lf 1116994971095728186) (lf 8560226107782356140102) (lf 11879456909)) (node (lf 93696104730988573316399126) (lf 12080611382) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076870067985174806694) (lf 16845135932) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195157) (lf 1153011674090078222) (lf 3195157) (lf 3195157))) (node (node (lf 12819030159) (lf 136348502524000) (lf 12819030159) (lf 12819030159)) (node (lf 14430052551) (lf 117653516156982) (lf 14430052551) (lf 14430052551)) (node (lf 9224444023323630321834) (lf 84669039607834) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3260743) (lf 17180360724) (lf 3260743) (lf 3260743))) (node (node (lf 3288670247) (lf 94564442882092) (lf 3288670247) (lf 3288670247)) (node (lf 62127843418129) (lf 102262903619642) (lf 62127843418129) (lf 62127843418129)) (node (lf 974899) (lf 140754334122032) (lf 974899) (lf 974899)) (node (lf 3375485) (lf 140748494503968) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286739) (lf 94563100622853) (lf 118753161838624) (lf 286739)) (node (lf 3154468875) (lf 94566322110508) (lf 3154468875) (lf 3154468875)) (node (lf 14564352197) (lf 9372062984415078187066) (lf 14564352197) (lf 14564352197)) (node (lf 9224480056518695862450) (lf 127558583386172) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812062219) (lf 12080611333) (lf 8191210149419573297200) (lf 1812062219)) (node (lf 26941189365801) (lf 837765196524503086) (lf 26941189365801) (lf 26941189365801)) (node (lf 2089183) (lf 1117019159478976602) (lf 2089183) (lf 2089183)) (node (lf 14093884496544365527102) (lf 7674584201973245181964) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1237015) (lf 131950455947340) (lf 1237015) (lf 1237015)) (node (lf 1126002723126591642) (lf 117659824504918) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136904835916005) (lf 124804099473422) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424547) (lf 891795194289242132) (lf 3424547) (lf 3424547))) (node (node (lf 11476967587) (lf 126452763689062) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 131948912263222) (lf 14027399367) (lf 14027399367)) (node (lf 8523735143) (lf 124807723647008) (lf 8523735143) (lf 8523735143)) (node (lf 3440987) (lf 82467130441750) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7158066364012550996100) (lf 94566321848325) (lf 936857579513495584) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 1080958476085887020) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038389123694614) (lf 136347495694412) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800679) (lf 1022435875957178438) (lf 8523800679) (lf 8523800679))) (node (node (lf 81000834017446539126980612) (lf 131950321729590) (lf 140751984590904) (lf 81000834017446539126980612)) (node (lf 11879686313) (lf 1080959575597465646) (lf 11879686313) (lf 11879686313)) (node (lf 1859779) (lf 126452159529056) (lf 1859779) (lf 1859779)) (node (lf 3195139) (lf 1153049057351761932) (lf 3195139) (lf 3195139))) (node (node (lf 5972893717) (lf 1080981565829988359) (lf 5972893717) (lf 5972893717)) (node (lf 12819325103) (lf 136351522422880) (lf 12819325103) (lf 12819325103)) (node (lf 9150666052579047833768) (lf 15234170900) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3244337) (lf 114354578259988) (lf 3244337) (lf 3244337))) (node (node (lf 99517413531813) (lf 1144050653854679160) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336231399437) (lf 126452159529014) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577312605488510992432) (lf 1022425978070679588) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3457383) (lf 936831191234314262) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 95666572050478) (lf 1044925280483213348) (lf 1368199)) (node (lf 1062946280693907596) (lf 1116987273910353964) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332287348809) (lf 1026938369496268886) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872496543863466164280) (lf 140753059471464) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214731791) (lf 102263641817146) (lf 7969930293024530235454) (lf 2214731791)) (node (lf 134152566751396) (lf 9372026949020989390894) (lf 134152566751396) (lf 134152566751396)) (node (lf 1892455) (lf 9372063007504822370404) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 8191029986742780477454) (lf 3178765) (lf 3178765))) (node (node (lf 12550627475) (lf 136348502523994) (lf 12550627475) (lf 12550627475)) (node (lf 11953832472922519257092) (lf 1144050656874578040) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2056429) (lf 1022425977131155478) (lf 2056429) (lf 2056429)) (node (lf 3195197) (lf 972874282441244692) (lf 3195197) (lf 3195197))) (node (node (lf 88858040197222780681601030) (lf 98967589961772) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966907023) (lf 1144016568389828666) (lf 14966907023) (lf 14966907023)) (node (lf 9445818464107210014928) (lf 140752723427366) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3391859) (lf 8560289131788860375062) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1384583) (lf 12080218117) (lf 140748628918310) (lf 1384583)) (node (lf 97318524510375) (lf 963865983540707374) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232909905947) (lf 1080981566635507798) (lf 52232909905947) (lf 52232909905947)) (node (lf 1040507) (lf 6051207673089068548108) (lf 1040507) (lf 1040507))) (node (node (lf 1204243) (lf 102263507877946) (lf 1153040265822011472) (lf 1204243)) (node (lf 11511308765289750265880) (lf 102266661716026) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 57731273498697) (lf 1022399588180606988) (lf 57731273498697) (lf 57731273498697)) (node (lf 3326229) (lf 7969786151448175050766) (lf 3326229) (lf 3326229))) (node (node (lf 104463940632718) (lf 139647037456480) (lf 104463940632718) (lf 104463940632718)) (node (lf 15503777987) (lf 126450682921014) (lf 15503777987) (lf 15503777987)) (node (lf 7584194637) (lf 1022431474957811738) (lf 7584194637) (lf 7584194637)) (node (lf 3457357) (lf 936856480001851412) (lf 3457357) (lf 3457357))) (node (node (lf 3825541157) (lf 1116987273641377836) (lf 3825541157) (lf 3825541157)) (node (lf 12396716465226405969936) (lf 1080966172667281466) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 111830139851395718072385586) (lf 124807857881144) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3473789) (lf 882796790993436704) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335429) (lf 963864887183458348) (lf 114354578489376) (lf 1335429)) (node (lf 11611234443) (lf 8412679162496524402732) (lf 11611234443) (lf 11611234443)) (node (lf 16443449541) (lf 1117010363385823308) (lf 16443449541) (lf 16443449541)) (node (lf 8389566565) (lf 1022435875420307518) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403029131) (lf 139650057412734) (lf 8191327243009885143088) (lf 10403029131)) (node (lf 62125695672361) (lf 95663954690094) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287299617) (lf 131949717749850) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304358756543) (lf 1153012773467504652) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 84023517546404981246148614) (lf 8926494796) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 173731159187500) (lf 1117010367412633686) (lf 173731159187500) (lf 173731159187500)) (node (lf 136904835915945) (lf 124804099670030) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309861) (lf 140747554865172) (lf 3309861) (lf 3309861))) (node (node (lf 12013887651) (lf 1144040757645852679) (lf 12013887651) (lf 12013887651)) (node (lf 14564270277) (lf 125351037239350) (lf 14564270277) (lf 14564270277)) (node (lf 17114734831) (lf 124809468690464) (lf 17114734831) (lf 17114734831)) (node (lf 3318163) (lf 999881586956828694) (lf 3318163) (lf 3318163)))) (node (node (node (lf 303109) (lf 1144008872278605868) (lf 972891874627551264) (lf 303109)) (node (lf 90673421238059478307651620) (lf 8486529189186280128556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311441649815) (lf 1117018059967332428) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 1022435876628267088) (lf 7986798647) (lf 7986798647))) (node (node (lf 774698310208405636) (lf 136347495350279) (lf 1044939574134423612) (lf 774698310208405636)) (node (lf 16174686353) (lf 1026916379263762478) (lf 16174686353) (lf 16174686353)) (node (lf 64328208785445) (lf 1144046255204073568) (lf 64328208785445) (lf 64328208785445)) (node (lf 3326211) (lf 792711602964168718) (lf 3326211) (lf 3326211))) (node (node (lf 14563877015) (lf 117656804884566) (lf 14563877015) (lf 14563877015)) (node (lf 1556656) (lf 1080989266974998628) (lf 1556656) (lf 1556656)) (node (lf 893003) (lf 124807857881108) (lf 893003) (lf 893003)) (node (lf 3522871) (lf 17180131348) (lf 3522871) (lf 3522871))) (node (node (lf 6641602578041397330052) (lf 139647037456508) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249124497688531386380) (lf 1144046255204073526) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 141303419363537) (lf 140752723410980) (lf 141303419363537) (lf 141303419363537)) (node (lf 3391851) (lf 999881586957058070) (lf 3391851) (lf 3391851)))) (node (node (node (lf 204807) (lf 1080959577006932014) (lf 7674728330355460833316) (lf 204807)) (node (lf 34637904994347) (lf 837768498414829614) (lf 34637904994347) (lf 34637904994347)) (node (lf 66526963769369) (lf 1026938369496318038) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775456473) (lf 7674485122781442850828) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3288473613) (lf 1026922978682372154) (lf 8191327250706466537534) (lf 3288473613)) (node (lf 16376045732) (lf 102266661453878) (lf 16376045732) (lf 16376045732)) (node (lf 108203214782563297027211302) (lf 9372026979807314968678) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293453) (lf 78069083930638) (lf 3293453) (lf 3293453))) (node (node (lf 1269901) (lf 9060712538) (lf 1269901) (lf 1269901)) (node (lf 15369543875) (lf 102260621656118) (lf 15369543875) (lf 15369543875)) (node (lf 2056431) (lf 1130525562327777302) (lf 2056431) (lf 2056431)) (node (lf 3547567) (lf 107756703383572) (lf 3547567) (lf 3547567))) (node (node (lf 127005338427555) (lf 1080962878159061036) (lf 127005338427555) (lf 127005338427555)) (node (lf 1071971074081079438) (lf 8855401027962940342330) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9445818464106941382832) (lf 124806381404208) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3252619) (lf 1153011674895384602) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1384581) (lf 12080332805) (lf 1153025969352065062) (lf 1384581)) (node (lf 105015240155279) (lf 1080959575597170734) (lf 105015240155279) (lf 105015240155279)) (node (lf 12765696389844702937114) (lf 1144031961553010774) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2056379) (lf 1153003977374351372) (lf 2056379) (lf 2056379))) (node (node (lf 3422740499) (lf 117656670355532) (lf 1153043564893814872) (lf 3422740499)) (node (lf 34638710399003) (lf 1116994974249844794) (lf 34638710399003) (lf 34638710399003)) (node (lf 66527500755017) (lf 1022413881831981068) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277079) (lf 972855590743670798) (lf 3277079) (lf 3277079))) (node (node (lf 122058542596238) (lf 1080989262411497479) (lf 122058542596238) (lf 122058542596238)) (node (lf 1646665) (lf 139646433067062) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 140754333941786) (lf 7315693613) (lf 7315693613)) (node (lf 3342673) (lf 972886377069330452) (lf 3342673) (lf 3342673))) (node (node (lf 7046897705) (lf 837764095133827116) (lf 7046897705) (lf 7046897705)) (node (lf 131955422724240) (lf 8486529196882861523002) (lf 131955422724240) (lf 131955422724240)) (node (lf 2007251) (lf 17181925432) (lf 2007251) (lf 2007251)) (node (lf 3383707) (lf 999890383049900064) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90119) (lf 3539327) (lf 936845484885409824) (lf 90119)) (node (lf 15637749925) (lf 963864884029259820) (lf 15637749925) (lf 15637749925)) (node (lf 12470404365078690807826) (lf 9150620990736868098106) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2023603) (lf 108858295500860) (lf 2023603) (lf 2023603))) (node (node (lf 1384601) (lf 125356405981191) (lf 1153043561538371622) (lf 1384601)) (node (lf 7010555477762724118670) (lf 7896044228741662457902) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 69825498701915) (lf 139646433230938) (lf 69825498701915) (lf 69825498701915)) (node (lf 14020088513050675347516) (lf 76969572302860) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013756563) (lf 125353251864652) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 12080382028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66527500738633) (lf 1022425976460066828) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277083) (lf 1153035863346249742) (lf 3277083) (lf 3277083))) (node (node (lf 158336117121040) (lf 125353252061284) (lf 158336117121040) (lf 158336117121040)) (node (lf 5436416069) (lf 1080981565829988406) (lf 5436416069) (lf 5436416069)) (node (lf 16175177901) (lf 124806381305888) (lf 16175177901) (lf 16175177901)) (node (lf 3178841) (lf 140751447654420) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597575) (lf 1035922481221517356) (lf 972881979022753824) (lf 1597575)) (node (lf 12550758539) (lf 1035922479141044268) (lf 12550758539) (lf 12550758539)) (node (lf 52232775720983) (lf 126450683035724) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443547829) (lf 1022431477776384068) (lf 16443547829) (lf 16443547829))) (node (node (lf 13624270987) (lf 117656670355510) (lf 936856480001851448) (lf 13624270987)) (node (lf 11879702701) (lf 8855401021365870575662) (lf 11879702701) (lf 11879702701)) (node (lf 1859683) (lf 1035953265466703968) (lf 1859683) (lf 1859683)) (node (lf 9408965512754617893054) (lf 855760899175579660) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1253401) (lf 117656804606038) (lf 1253401) (lf 1253401)) (node (lf 69823216672815) (lf 131953475846234) (lf 69823216672815) (lf 69823216672815)) (node (lf 136904835899561) (lf 1044959917650018318) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375405) (lf 91262015504404) (lf 3375405) (lf 3375405))) (node (node (lf 88255274378863047984037892) (lf 131950456045680) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 1035953265466703926) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 1022408385884373028) (lf 16040911023) (lf 16040911023)) (node (lf 3514795) (lf 1153011674626949142) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 837765197262700590) (lf 140752387293216) (lf 1105927)) (node (lf 97318390243469) (lf 8855473077860397006892) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798002144061571270) (lf 1144040757645852748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783975) (lf 140754334384208) (lf 17114783975) (lf 17114783975))) (node (node (lf 1215997189164187654) (lf 139646903238710) (lf 999913472794427452) (lf 1215997189164187654)) (node (lf 12550840499) (lf 1026916380874407982) (lf 12550840499) (lf 12550840499)) (node (lf 130307766132901) (lf 9150621013826612281444) (lf 130307766132901) (lf 130307766132901)) (node (lf 3383707) (lf 936826793187508238) (lf 3383707) (lf 3383707))) (node (node (lf 1270046982567772170) (lf 9060483162) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4765294659) (lf 1117019163505655910) (lf 4765294659) (lf 4765294659)) (node (lf 909355) (lf 17181925396) (lf 909355) (lf 909355)) (node (lf 3309881) (lf 91263223513108) (lf 3309881) (lf 3309881))) (node (node (lf 1368103) (lf 783720899202629676) (lf 1368103) (lf 1368103)) (node (lf 14027415695) (lf 102260621803578) (lf 14027415695) (lf 14027415695)) (node (lf 141303419347153) (lf 124805710315558) (lf 141303419347153) (lf 141303419347153)) (node (lf 3285391) (lf 8191237156723686408214) (lf 3285391) (lf 3285391)))) (node (node (node (lf 598033) (lf 95666438111278) (lf 792724797640802342) (lf 598033)) (node (lf 34637770711055) (lf 1026919682764734510) (lf 34637770711055) (lf 34637770711055)) (node (lf 16711885015) (lf 8486529212276024311894) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410315284712) (lf 792710503452540940) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9731956877) (lf 1080966174076698682) (lf 8560226106682844512324) (lf 9731956877)) (node (lf 34638307581975) (lf 126455917625398) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076870068535266394278) (lf 9372063014101892137072) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260687) (lf 999877188910317582) (lf 3260687) (lf 3260687))) (node (node (lf 12819062927) (lf 131950321729632) (lf 12819062927) (lf 12819062927)) (node (lf 12027736542807803314182) (lf 1116994970222805046) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2056395) (lf 1022408385213284378) (lf 2056395) (lf 2056395)) (node (lf 3342661) (lf 114354578489364) (lf 3342661) (lf 3342661))) (node (node (lf 1035923583015338118) (lf 94563100704812) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750395977) (lf 1035930175722438714) (lf 53331750395977) (lf 53331750395977)) (node (lf 958515) (lf 1022439173015715888) (lf 958515) (lf 958515)) (node (lf 3473785) (lf 90163711868960) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 155659) (lf 98967590314028) (lf 140749299908640) (lf 155659)) (node (lf 3959791659) (lf 1035922479140929580) (lf 3959791659) (lf 3959791659)) (node (lf 14430134467) (lf 1080966173472718906) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 118753900298300) (lf 1859795) (lf 1859795))) (node (node (lf 1138699) (lf 131953476034672) (lf 1044931877552980016) (lf 1138699)) (node (lf 8781505959783715618958) (lf 8486340039101441851438) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 17114587351) (lf 125352647884890) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902529118) (lf 140746883858444) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1243006692703223812) (lf 126452897726540) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1126004372998078634) (lf 136351522422860) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 108807751456828358694338600) (lf 1044959917515800588) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277089) (lf 82465519747092) (lf 3277089) (lf 3277089))) (node (node (lf 2617548835) (lf 1080990363466727526) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 6443188278) (lf 7047094345) (lf 7047094345)) (node (lf 7584211047) (lf 15234203680) (lf 7584211047) (lf 7584211047)) (node (lf 3342681) (lf 8559982887014198624278) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1335443) (lf 1080958477629521964) (lf 936856480001851424) (lf 1335443)) (node (lf 24741897609229) (lf 1144008871808548908) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151174) (lf 139646433181772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147495) (lf 140752723673156) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 8926265398) (lf 1044949469739221048) (lf 1155085)) (node (lf 11879702673) (lf 95663954804782) (lf 11879702673) (lf 11879702673)) (node (lf 811043) (lf 1144039658134208608) (lf 811043) (lf 811043)) (node (lf 17249018097) (lf 1153035863212032012) (lf 17249018097) (lf 17249018097))) (node (node (lf 5972893719) (lf 1026938371845161046) (lf 5972893719) (lf 5972893719)) (node (lf 1564847) (lf 125356405981280) (lf 1564847) (lf 1564847)) (node (lf 9150666052579048063144) (lf 124805575901204) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3457327) (lf 104457765650452) (lf 3457327) (lf 3457327))) (node (node (lf 99517413499043) (lf 136348502556792) (lf 99517413499043) (lf 99517413499043)) (node (lf 6107521091) (lf 1144039658134208566) (lf 6107521091) (lf 6107521091)) (node (lf 1974385) (lf 124805576097828) (lf 1974385) (lf 1974385)) (node (lf 3359079) (lf 1153012774138593302) (lf 3359079) (lf 3359079)))) (node (node (node (lf 581639) (lf 963865986695086126) (lf 8191147092427720228900) (lf 581639)) (node (lf 792728653582860428) (lf 9150666019036560490540) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798002144061472918) (lf 136347764326476) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528305946681) (lf 1044959923018727518) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1433743) (lf 963872583764852794) (lf 140752387293244) (lf 1433743)) (node (lf 12550824083) (lf 9371981913024715604014) (lf 12550824083) (lf 12550824083)) (node (lf 9003074085041039229092) (lf 1080989263216902244) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260681) (lf 6493929531958414721038) (lf 3260681) (lf 3260681))) (node (node (lf 1269907) (lf 131950321729626) (lf 1269907) (lf 1269907)) (node (lf 8338874188302428700867) (lf 131953475944560) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133264657432618) (lf 124804636540950) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473723) (lf 96760781733908) (lf 3473723) (lf 3473723))) (node (node (lf 30239724199971) (lf 98967589666860) (lf 30239724199971) (lf 30239724199971)) (node (lf 14966988943) (lf 1080966172667117626) (lf 14966988943) (lf 14966988943)) (node (lf 141303419314353) (lf 1022431475763118118) (lf 141303419314353) (lf 141303419314353)) (node (lf 3457393) (lf 8560226081394077073430) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1106053) (lf 12080685110) (lf 936839987327336486) (lf 1106053)) (node (lf 91277957943850287122169870) (lf 98967724458030) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16711885001) (lf 9150621006130030886998) (lf 16711885001) (lf 16711885001)) (node (lf 1153058410180968664) (lf 1044912086343385100) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 14026940557) (lf 1116994970222804999) (lf 1153035867104346182) (lf 14026940557)) (node (lf 66524279136297) (lf 139650057355318) (lf 66524279136297) (lf 66524279136297)) (node (lf 1908841) (lf 127558583541864) (lf 1908841) (lf 1908841)) (node (lf 3227925) (lf 7305658328797149446158) (lf 3227925) (lf 3227925))) (node (node (lf 14966513807) (lf 8322285573) (lf 14966513807) (lf 14966513807)) (node (lf 15503794375) (lf 6040420406) (lf 15503794375) (lf 15503794375)) (node (lf 1941613) (lf 1022421579353014298) (lf 1941613) (lf 1941613)) (node (lf 3293511) (lf 936853181466918932) (lf 3293511) (lf 3293511))) (node (node (lf 3825541159) (lf 1026915279751790636) (lf 3825541159) (lf 3825541159)) (node (lf 62128917192777) (lf 1144016568389943354) (lf 62128917192777) (lf 62128917192777)) (node (lf 811091) (lf 6644269112) (lf 811091) (lf 811091)) (node (lf 3391869) (lf 792724797103849504) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548899) (lf 94566926090284) (lf 122052099375136) (lf 548899)) (node (lf 11745468587) (lf 1144008871808434220) (lf 11745468587) (lf 11745468587)) (node (lf 1728709) (lf 1144016568390221882) (lf 1728709) (lf 1728709)) (node (lf 2007157) (lf 17180680252) (lf 2007157) (lf 2007157))) (node (node (lf 2885902347) (lf 12080685180) (lf 7674737344151785357360) (lf 2885902347)) (node (lf 26941189365777) (lf 9371783754641110941742) (lf 26941189365777) (lf 26941189365777)) (node (lf 53332690018385) (lf 126452159529050) (lf 53332690018385) (lf 53332690018385)) (node (lf 115457101795695841518534718) (lf 8191093036038052151308) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 47832447000599) (lf 136348368306252) (lf 47832447000599) (lf 47832447000599)) (node (lf 9224227823600260169882) (lf 117659824554070) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136905372803303) (lf 1022407284896333838) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195173) (lf 936831191234035732) (lf 3195173) (lf 3195173))) (node (node (lf 12013838499) (lf 126452897906790) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 136347495645238) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 124807857881120) (lf 7449927727) (lf 7449927727)) (node (lf 3473755) (lf 882787994900365334) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1089541) (lf 94566926483500) (lf 972886377069330464) (lf 1089541)) (node (lf 33538393350157) (lf 1116987273641721900) (lf 33538393350157) (lf 33538393350157)) (node (lf 122610110881991) (lf 8322285644) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800663) (lf 1022439174492110918) (lf 8523800663) (lf 8523800663))) (node (node (lf 9887797121270329483268) (lf 131948911968263) (lf 140752387293240) (lf 9887797121270329483268)) (node (lf 11879686289) (lf 1116988373153300526) (lf 11879686289) (lf 11879686289)) (node (lf 1859747) (lf 1144040757645852768) (lf 1859747) (lf 1859747)) (node (lf 3227907) (lf 675618010907705358) (lf 3227907) (lf 3227907))) (node (node (lf 3825475609) (lf 1080981567373705302) (lf 3825475609) (lf 3825475609)) (node (lf 17114325179) (lf 12080611424) (lf 17114325179) (lf 17114325179)) (node (lf 9150666052578913616040) (lf 6644269076) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260721) (lf 118753161642004) (lf 3260721) (lf 3260721))) (node (node (lf 125905692598437) (lf 139646433460229) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535388872717) (lf 1144040757645852726) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510795824) (lf 1022431475628900388) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3539303) (lf 972859988790149142) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1630343) (lf 95666437881902) (lf 140748494667812) (lf 1630343)) (node (lf 1062944631225090188) (lf 9372062976718496792620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769431) (lf 1080981565830021206) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466033208) (lf 639588114242846732) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3288473615) (lf 102263507648570) (lf 8191291221909447508030) (lf 3288473615)) (node (lf 16376045746) (lf 1116988373421981742) (lf 16376045746) (lf 16376045746)) (node (lf 57731273252903) (lf 1144039658134405220) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195149) (lf 1153003977508569102) (lf 3195149) (lf 3195149))) (node (node (lf 12550627467) (lf 8322236421) (lf 12550627467) (lf 12550627467)) (node (lf 11953940559313576148996) (lf 139650057355388) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941707) (lf 1022431474689376278) (lf 1941707) (lf 1941707)) (node (lf 3244349) (lf 999895880608120852) (lf 3244349) (lf 3244349))) (node (node (lf 88859811084653856798556166) (lf 98967590010924) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040648847) (lf 963872580879171642) (lf 16040648847) (lf 16040648847)) (node (lf 9445818464107210014896) (lf 140754334040102) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3424627) (lf 1153049058022850582) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1646727) (lf 12080685132) (lf 7674701309857208188966) (lf 1646727)) (node (lf 105015240155303) (lf 95663551856686) (lf 105015240155303) (lf 105015240155303)) (node (lf 50033349713947) (lf 9372026971011221946454) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007707) (lf 675616913677795340) (lf 1007707) (lf 1007707))) (node (node (lf 1543675923) (lf 102262903357447) (lf 1153043564356943952) (lf 1543675923)) (node (lf 11511308765289750265880) (lf 102266661765178) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66528037642343) (lf 124803965255692) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162391) (lf 8560081961807954444302) (lf 3162391) (lf 3162391))) (node (node (lf 122056126677134) (lf 1035953267547095140) (lf 122056126677134) (lf 122056126677134)) (node (lf 127008023044291) (lf 131948912148534) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194605) (lf 1022435873004388378) (lf 7584194605) (lf 7584194605)) (node (lf 3490125) (lf 972885277557686292) (lf 3490125) (lf 3490125))) (node (node (lf 7046766629) (lf 94566321930284) (lf 7046766629) (lf 7046766629)) (node (lf 12396716473473078722576) (lf 1116994970223116346) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2023669) (lf 124808529051704) (lf 2023669) (lf 2023669)) (node (lf 3506557) (lf 891803990382395424) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597573) (lf 94566926204972) (lf 118753161871392) (lf 1597573)) (node (lf 11745452195) (lf 9150548925446248644652) (lf 11745452195) (lf 11745452195)) (node (lf 134154915823812) (lf 117656066375756) (lf 134154915823812) (lf 134154915823812)) (node (lf 16712114405) (lf 1044959920871243838) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476770955) (lf 139650057429118) (lf 1153040263674527792) (lf 11476770955)) (node (lf 62125695672337) (lf 1080959575597350958) (lf 62125695672337) (lf 62125695672337)) (node (lf 1585320401457315920) (lf 1144046255204073562) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445881521099734106334) (lf 7674638245168773726220) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10268893331) (lf 9060712524) (lf 10268893331) (lf 10268893331)) (node (lf 1564735) (lf 1144031965176905814) (lf 1564735) (lf 1564735)) (node (lf 136905372803301) (lf 78071969841166) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162407) (lf 84664543035412) (lf 3162407) (lf 3162407))) (node (node (lf 8338730055520019054755) (lf 1144040758250029158) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 131948912312374) (lf 15638012101) (lf 15638012101)) (node (lf 1974511) (lf 127558583386144) (lf 1974511) (lf 1974511)) (node (lf 3375457) (lf 1044917583901622294) (lf 3375457) (lf 3375457)))) (node (node (node (lf 565253) (lf 1144008871808172039) (lf 1044949469739221024) (lf 565253)) (node (lf 90673421238059478307651596) (lf 8855464070661142249516) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 135804250415255) (lf 125352647884876) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 1022439175163199568) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 136348502523958) (lf 140750239547452) (lf 1171471)) (node (lf 8855234388183685070992) (lf 1080959575597514798) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 107598678076773038304280644) (lf 136347764326496) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3416479) (lf 78069083832334) (lf 3416479) (lf 3416479))) (node (node (lf 14496768150) (lf 1144031961552699397) (lf 14496768150) (lf 14496768150)) (node (lf 2097342) (lf 1117018063994028132) (lf 2097342) (lf 2097342)) (node (lf 892971) (lf 124808529051668) (lf 892971) (lf 892971)) (node (lf 3178809) (lf 90163711868948) (lf 3178809) (lf 3178809))) (node (node (lf 8412490009117514285188) (lf 810743601981407276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124496039062568972) (lf 136347764326454) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419363505) (lf 140754334023716) (lf 141303419363505) (lf 141303419363505)) (node (lf 3441003) (lf 140747555176470) (lf 3441003) (lf 3441003)))) (node (node (node (lf 335879) (lf 1080959575597105159) (lf 1153030367264423972) (lf 335879)) (node (lf 34637904994343) (lf 98967724064814) (lf 34637904994343) (lf 34637904994343)) (node (lf 12691792317210438467608) (lf 1080981565830070358) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141303956283609) (lf 1152999579327774732) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5435957261) (lf 1035930175722176517) (lf 1153040264614051902) (lf 5435957261)) (node (lf 34638441930791) (lf 12080218166) (lf 34638441930791) (lf 34638441930791)) (node (lf 131407277777063) (lf 1117019159747559526) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326221) (lf 855761998686978062) (lf 3326221) (lf 3326221))) (node (node (lf 1261708) (lf 139647037456474) (lf 1261708) (lf 1261708)) (node (lf 15369576645) (lf 102261024309302) (lf 15369576645) (lf 15369576645)) (node (lf 1958091) (lf 1044959918186889238) (lf 1958091) (lf 1958091)) (node (lf 3178821) (lf 114354578456596) (lf 3178821) (lf 3178821))) (node (node (lf 783718705347707014) (lf 1116991675178090540) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1071978771065159822) (lf 9150548933142830039098) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9445818463007429755056) (lf 1022424879364341808) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3375481) (lf 1153012774407028762) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1646725) (lf 12080685146) (lf 7674728331454972461094) (lf 1646725)) (node (lf 131404458762415) (lf 1116988373153005614) (lf 131404458762415) (lf 131404458762415)) (node (lf 12765696388194831515674) (lf 125351037239386) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756268) (lf 1153006176397639692) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5570256915) (lf 8926216268) (lf 1153049062854688862) (lf 5570256915)) (node (lf 33539064487979) (lf 102266661994554) (lf 33539064487979) (lf 33539064487979)) (node (lf 66527500754985) (lf 124803965452300) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293463) (lf 140747018305550) (lf 3293463) (lf 3293463))) (node (node (lf 999903581216882830) (lf 1080989263955099748) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 4899528773) (lf 117653784674358) (lf 4899528773) (lf 4899528773)) (node (lf 8389501005) (lf 90166597550112) (lf 8389501005) (lf 8389501005)) (node (lf 3342675) (lf 1044943972181000212) (lf 3342675) (lf 3342675))) (node (node (lf 11342766245) (lf 8412553061706957799468) (lf 11342766245) (lf 11342766245)) (node (lf 1728595) (lf 8855464078357723643962) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 104460248924220) (lf 2007219) (lf 2007219)) (node (lf 3408255) (lf 1044926379994693664) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p27540 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x113c57e91d716a5477e8ea8b5523be164433a916b0d21477e227917315f947761bc84e4a3b71fec3a485ed8cea1a442f68304a3ab475459451d9a2361fb28eacb35161e1b0457e8b5323ae1fb43fe8791075647528ebc6790ade19fc342861d06322cfc2c489dea3ab19e42aa85510666464458e84930c921a9a8c8c401090a11e2360c4950d8145d631a85950d1d1e4e3d29190889f054c227831314d91afe1cf808c889f2ca4360844f0802124458e444f889e45d42cc867515d618e434b87ff0d7e1e4c23c83ab161d474e0a387090e071fa438151d18e1e473e26f806ca39b1c343a1c7dd0e85472e10385348e8f1e743a351c9880210c2363c6c70e4d0c3e303830ea38f164434751c58f82153a8e1c5a105114706324869e8fdf1afc3f751838cee0eac2bf9182a37f1b1c3f68680862719f41108329062546f606783dea37719dc3d291910f221a3c36385e10fda19fa8dcc7fd0f21464633b847d08f615148c846958cea1a528dbc59f0ba946ce2ce86a4a35b18e434947a58ce61fec3ff86c70d7e1fb43c991ac8d871b0c3d2514b80da452c17c51ad88fa11ec29e85e50cfd1cbe2c886390d1d1b068d68153044229b45948677089e46cc5aa859915d618e4193869710061b04397832b044229b48d98b5515d60c9c2cc820b02f602fc13791b585260cf28d9c5610cfa0cdc8d88607062146862c091a10d1d102e205840d006946c633e83370d4d0c5633e8314889f113c5aa8b35090e2ca2227d1ad0ac219f4594832d09061a9c3248b1d090a2cd2224c44f0c0a11228d7c5990cea18e41938690a35b054c19591ab8cfa0c4a8d4c3b3076200d28d3c6750cfe1cc48d2c6750c6a165434844dd895613728d1c4b30b4a0de432584eca3431cc4342519f840607fc267519d896612dc0f0519ba2121a3a3ddc6c70f76153a8ccc54f04d61ef43f8872aa32f0ac41a047998d861e628cac7f10f253a9e7538792a32745c440051918bd61a3a8c7c4b5096e00d28c6c7f50eeb1f443ba518b8b6a46263f787f10f95461e88087c8a30b0eac33a91838ffe1afc3c987fb0d8e1fb433f85e508f146062c8917f8cea1a428bec58904a145ee0678221066a0a328bcc0bf07b945de5369175864e2baa8b9c32315d51cc68aa87fa8d8b1b14398472d8e5a45c63f287b2a2df084c135516d841a0a641355107a20e153a8b5c63915d545a634b9167a29e09aa8b2c54f0f2e458e3e887c0a2c30ae4128515f85860c128aec21305860c32347c6750d1d456e1f285b2a2b311e41de87910ffa1dca8abc79122ab1ff43f642718cea1a5c8a78270a2a71f4439751518cea084c19282730d2e453e39787d11005453602a81df0b4e44b217bc2f700da452e3a284df8f8e1b3a13dc05509be09ec0f042dd808607fc0c981c085a70b4c2ff82dca2930154100827703bd043609880f9021a06148a3c6ed029b1fac385414b829a003c0a5514581b6060281ec2c7061d40de3038613088d40d681a9037070240f2821d043200607f4806504383f207ec80c503fa07e410c1c7903ca07f0e441c6903ea06b0e0c1c69034a28713841cc9132a283064c0df513f8c520b5a89ec20103fe0942817d13d20620e1c81f502da05a0e041bf902ea05b40d41c3902ca07344fc81c837f206144fe1c2838b205944f61c7838b205d44ee33e821b0ad944e6009800106a944ce02a9132a26f07e41795135802200040fa81a4a267078c019837aa263015c1cc808c8e2f1fac38b512b80aa44aa896c1ff225944be0088001034a15f40d4512d80aa064c0f1512b83c60074046512780aa08040f247698fd21da2892c67b0c8216ac19886a08d0f0e8c046454ba24a1a1c3f686c70e921f4c182854b0be9449629d853f0bea0c143eb87e50e99448e1958c42a23f16b41f1511b8ffa1d22888c675058618e418691190d21443e890849ea1771ff43cf4ea78d7e1ffa662c3730069324e85c8ea7076e42ea621c67d22212ec6067828c8a5f337429787ed0d8e1d243c887fb176114be2978cdb19ba19d45a28c431926440c66285790cfd440e314911a9927185c30e8cc5223e06ec60282c705b5310e621857f0d0931b633e815306564442297ca470a5e336a565c4b10999263e37d87dd0dc914be29786c70fda337433a8b450b021a1418c898f058e3012297ccdd0cea1d243c887fb19b6448c892852f180a083c18c9127064a0c7c56591290282440c2f9830a8a5f19d433e852f0656054c1884bb19926449463686391761440e0a0847b192531b633a868f0a8a1a4c18f8479221e1004602910318d9448e33a84831926124463686370802448a894c0cf02f5449e33a83050bda1a4c892c4871925448e347854508f14486880879ea23f0c6488d8a46a23b188c88dc1bb05b944663ff874b8fe21d2a88bc67d061d44561cf8534a22719d43c887930d8e1afc3f687ff0cfe14e4347511184360c4a887c67d0cea1a3c29785450b3211f4565814104420c5a886c6750d261ffc35f87930756160c88585ef08f1442e33a8599041a1a44884c54f0ffe441e3f887bca20b0b0c18551038be612442cc8acb019e151c2a19103061a0504197817aa2070c8c5d851018ffa1fea4c7c5810cfe185c16b8b448a5f2ec431c82cd131e1a4c347831f064e16345658221019e0a44146820103c514b6296808b0a5d) (q (ReplayFast.packedGroup 6 0x64638981908da31c540c8406d8da601b2365c6d100d91b26365806c8d7b1b2403640198d7a006235cc6b900311aee35d80188d6f1adc00c46b58d6a00623a8c7510eba201c34b43058cf20c12186c67906190c1e33c8306861719e4185467f8ce619fa342c6730d091a5e33a869688fb19dc23e44818cee120223cc67708f111ee33b847a88ff19dc23f44c189521302261c4a9098538c633d8e308f6719ec3d9479189661e428d9c67b2365470633d91c084f7080413d514d83fe45328cfc4b1233d45ee2d6917aa07b19f481e514183fe45028a1c2032285077e02a81de83c301540f041e380aa078a0f3c05503cd0dee02b837a8d4719ec35146a18cf61a82352c67b0d491a7e33d869e8d4f19ec35341e580aa07920dfc043037d0c5e33e8316833f12dc0cf434f896a0d3a276c4b309d904960298124817b010405e44cf8962133a268c4b109a113ae25984ea89d312cc27444e78966139a272c4b309c906f602181bc838b010c0e241c1808607020e1c04303850d860228360862319f418844d38962134a8f1c67323c5477e33991dea173010c85c44cd8b0a1332413c587104d467602a919ca24b1aac89246b38d660062900c0e101ca404a053c0a70ad947fe0e984f721110d361bd84b5069a18528f7c565044e089430a8411881e104401a40ad8aca158c056918ea3cb165426d51e38cee19e45f651df8cee19d465251dd8c8a167c259851723b9476e02b8448929718844a551bf8c8a18842338668a34316642ca8acca2f300b41d991fe8cdf102420f466d8cda17dc33751558766033405650bd88da112285cc075004a07024dcc6731371351e25585970c7a074c26d47498ce6351a363c6c70e911cb6396826a9c7718742bc86818ce61a026f6c4b31bd938c632087b28e531f4439446838ce61a0a6f6c5170c861e426ebc401091611ea6a3c68122aa476a688d0bd097642e257cc48b0d1d26e68df87489243010c16c490d8cf2084c190830492070ae412c48ff80860b4a413c04100860aa410b82528f83010c16988968f7f454c3a747bd83d6374a3d9c59d0d411e462cd84e68e571e443fe879f093d19c62d082b10bad1336258861f0a3e133217bc2f70082010c8f18af90ad21cac2e882530ba2145c27784a90cf619c430586010cfa1ef42bd882712b226e447a8995106e0eac10786350b2a153c3df87c10fca1f443d9879709b20d8c1d58971232224ec248883d88ce111a413c0450cf619c430585f90c3a107c23388ff107a207c4108827103a0eac24386352226464247fc041008623fa3d6c7d10f5923fe6f68dbf046a34423dec921121a232c48e881711fe18d42ca831910ce240a395c2f70086478c28b84ef15f219ec338860d0ace157433e85f90bb61cac15c82d90f7a248448688cb102e23fc48186350b2a203c433c48723411ef602080451c8e38c41db8d108e570a4c2548959137223d44ca891d0c6a165415c82b10af60eac41b8867041e0c942a787bf0f7a1f943f887b30e561df4137836322f11b8602487e90dc203023bec59509b11b363ee86cd00d91c463be81830eb61c423c5d1df00d90bde2fc91e523c614ac2ae92010bb62be48f785170972183430485690b5e19347238da501c61e2c15e808d08da04f46a3803b1bae38ec1c082d705720ac40e282f7224e067a726c7ab0fca1fca6ebcd470076038c1bd8033069238c41c382b105ef35840258dfd026e07846eb82e303de0bda3c5ce471b4a038c3268e4d071a04e424e83f70ef21f743c58462a41b09dc0f0520b886e10f40be52098f0e1bde3f486f68fab1fc43ea85f4a403478c8f286010bf2480433446cf8d9e01b2376c7eb0dd9481e03680b123da1b2a902c78b0fba480e386818aa4030fec2e8852b08e202342ae80510ad2015414580531bfa37b46b08d2b1bae0b8c13088448daf03dc08d414d8302053436b51ff86f60f8a8fec327152947a65b491e9178547ee400873b8fca1cea3ebc7e50fae17d28fcc7dd0f1547de38491f58fd21b828f9c7b50e9d47c61908bc2a3df159c2ae91e6a3db1fac36b51eb864647a61928a80a3cf014402b83dc901f0c6440751e58c0215742fc85290baa0e843324af98c1a19f42fc91e30a3e386416b8b4115f20d0c18c82b913b1478e30085f90ccd478636b87eb0df131562438c54929711c433449499296252404646cf8d9e043c3e386f089bf01b426f878ca3bf1b343ee8778a3af014414847198fba1c628eac0eb011942ee15e82bb01191a4633c83232359113e25190bb0f210c3e3488afd089e2d548ea85590aaa1544196830f0d411e163f287848d231a445a9516b81e202323fdc75d0ea11a4634887fb092a2d523fdc6910906477c4ef8587169a16448b5868f23c21fea348d1df13be478c5aa91d70fda1ff43fd916b0b0e2d342c8867922e61a428f1d1d50aaa154419986a48f6b1f443da51dfa3be47863fe87ed23ad458e2a791630e9d457e33c832322bd477e3a4820f063219e48ea85550aa247845aa84950d4a0c7c8ef51e1a2e6083c18c87490cf2477e18282c315d547562b785590aae15448ea8b550cea113c57e8b2923be2d342e385c90b0e161458789df16a62cfc1d5820f0952475c3fa87ed0fa21ff43e087fb0a9e1664536916b019e0f7c1468483063e1a4a8efd1df0ff61ff43f691d516aa) (ReplayFast.packedGroup 6 0x39c98253298dde1b92083c1070c294c9e07b810ea5bf03dc96f5325832e070236ac0b10dc21b52991c4c90a6d1b76034806700d6069438e86f30dba4c86087800f01614c6e03480670022005498d531f8e324c7636c80b0a63702c496b810ea63303e408753178dda043a98ac71d0de54c4e171818f03b11b8e04886e2a5bf043c96f811aa6230b2c01a530f8122030a371c0c1261e1b8a382c0fb0292046c37d8704a61f47b405945ed8cf24c3c3dc874f100617b2987c5e90be24c368bf92eba2320c12208c41125d6111c662c12319894c2e10281c0a613462c33f52dda3524b72983c48725251afe02286bea60b026c05e53038f3a1952980c48b24d5432e2438aa4a18b18c422b8485085d407e86590c50936407a63fc489091631fa97fc53922fd4bf638987de8a9718fc161854aa5f703ec08c52f981ae035480352f7812a030297ac0e301b23b6a979c6fb02314bc61c68e40a5df1c7436545118d961e6c28852ed8a7219fa975c41108954ba63038613089544161c9910498d7063c0d24c5d848e06fa62acc6b18aa3172973c61d234d4b9631c92aea243448425152e38b021a12970c10f25bf1bb437c52dd8b4a15b296dc5990d2d4b6619683112356181c2b086a0a5af1b6c37852d1a39e4b4296ac62d0d254b4e0a08314a5a31e3423051efa3de445a967c6370d254b362bf8684a59717ac2a28478a59320143fb86950d2614e4963c5e10cfd4b161a8845325214b0e31692ae8fe316643f852c18b4a192c1bc84e4a57f0e9429b52bd8b321a523acc31d0eb21aea95dc62f0fad4ae610b828ca53715fc94d52b78af2160451f52b58b521a92959d1a90ad94ac63a182f8a223189c88852af8cfe1cc434952ad8c4e2b2a928c61f24a115262a48478a5570b1c94152a98afe30ca953c6ab0d47190435152a5813600d2951c5ab24ed4a862c0867ea53f190c276503d865240f2916c57f2459188e3118668a227444c3c9529d8376133a94dc58114214a668c98d46a52f12ac31e87d6a52b0b1c18852938f4a1a4a948c629083d4a3e11391aaa51b13bc273503d844240f2945c217054e0952944c7130fd947468e88180a50f074c83e52858c324862941c62305ad455e8ab847ca50316a4353527f81020ff293ec2c705ad49ee32486a6a4f30cec353527786621a9a93ac6ed0d9149ce0dd92718b12134a10dc21b222d49be16386148f171e2c1fa526d8f322014349526b8c5a186492e52698ffe1fbc33f52678af2187433f5265844a498e113840aa4c306bc12852518c86494234fc6470b461a7a92fc3292455497688984790a7a151433f87310d1d496e3d0879f0fde440433f85390d1d4966880847924af151434752518a2a13ae27284eb0aa2169c8cf925103bd49563988680a4a7065c0de52518326133a927c5a30c8e0e5c1d284e4a49b168c32384ed09ca080c29b524b8406077a924c7f70cfd491e0cd81dea48b465423c524386aa1d9c03652418ca648fe3c087dea47b1f543ff45f58f3217d291dc62108de19a291cc7ef0fc148de30d84f30ca948d610d8314a4671e743ca5231851a0a3c10f81e2a45f1ce4365511183760b5287fd11121fd48b68ab8680a457088488b522983fa07bc3ec5227823a489637b86bca44718945655221855e0aac046521f87561f1a90ec5ab2381486e19885ab0d4948662bf867ea42f186490ac57f241e484e8ab867ea42310dc239520f880248361d58478a3cb19242478dd6a38b08140e251ad841214c28c8c2b7056a02328c2c3ab08f945e63658739054945b62bf91a6a2d3115c329515d84260c328acc2090a6945463208dd687b7157c1ed5111a16e194487e510586920dea6ebc5a90d3d240e88387b090cf09943dc47fd89e6194a3f8c67522d11fae33b91588a9719cc2a547e9804245e23f2c67310cd09c62cc82708fc715cc8c247dd8b3245423edc32322211f6625591e48daf012c36b477d89561df23e9c58712051f4602a920c8f9f19d46eb47c78cee46423e2c59322d91f0e190915c8f5f19d48d643098cf20c2225fc4a9097d136625584d8835700f40d541a7807a069a0d4c03d0351069601e81a486ab00fc1aa4357807e0d5a05ac039016902c601c80b0816700e405940b7807202da08ec04b0239046e025811a8233012c08c40c38092030a060c0490181031e02480c6818b012406241d7809a075a0ecc04d03b1075602681d4822700ec0894359807e0d620d6c03d0359044601d8110821f00ec08747a98cf244121b3c04f06cd0da6027836886cb013c1b2436b809e0daa349c6750d25136e25584da83231fc40c847a78fe21ea2389c7fd0e251e063fe87ae8ef71ff43c046b98f8e1ae23b2c7c70ec91c8e3e387228e371f1c38d46db8f8e1b6a39bc7c70e6d1b9e3e386e68edb1f1c3bd47638f8e1db235bc7dd0d6d1d763ee87628e431f7439046fb8fba1bea377c7dd0ddd1cf63ae873c8eef1e9c3bb47b98fa247123d5c7d10f9d1b463f286d08f3b1f943f1475b8fca1eaa203c75b080d1d9e3ad87668f1f1d6c3c747718eb61dc23cdc79d0f711d663ce87588e731e7439c47258f3a1c9238ec79d0e391ad63f586b48ec31fac3b047558fd61d52359c7e90d651dfe3f4879a8e3f1fa438f45f58fb617d238ac7d90be91c4e3e985f48a9f1f142a746d38f86153a203c77f080d))) (q (q (ReplayFast.packedGroup 6 0x44aa08c3a108e51076027841ca81f006c011808ca81b065c168534fa69e044aa05c04b23a150261a58360a80f1914321837aa80b4414a01c5a509cd50060989318a7ff027c050856ca7fb00ec0c5870b0e1a1bb43668009021d4fee2648360a72b07fc9ca46cf80761b3a9fcc34709ae0d9a05ac091076e02d21e8c40908a10f1e1e383d10ad94fde1d083fca7eb1d843b553f387a60f5c2b653f1810e02242708534a79707bc9e55323873e4c8a9f7c6cb27db1d1c17953eb83d6063c0d453e98812119c310841ea7cf04a496f40058ec6473c0028364a7cb03ec07e85f508fd451e0c19147021d1a1e0788686a7c7025406153e18852357a3d3c4c10f4e1ec29efc5b12739387601f91ce9c37387424e8e1aa7bb392c24c8e4ea7b7028c8c74d759aee12746ba53d78aca4f5a692c0d51a494f661be921d27714f5e12b930b04a94f562d88d98a7a70edc06f80b6a7a304cc08753cf82524f3607b8118a7970b7c17953c987424cd29e3c4b109664eee59d8b3f09ee2cf29dcd3b91c5a0e1c72047bda7761ef46dd53c58b9e14b29e1c0430082095a9e0d1cf0ca21d1417c53bf81b64ef604980b0a61712c425b930aa7574eac5a353bb83ee07c46d353b9871e0e2c71353b7a67e1b229dac0db01c63422990c6cd0d921b643769320a7671bc408753b19c82127472547398b621ce298bc397262d39267248e3d093238fa724c49d093639229d7cd43093a34fa9d6c6fd0235491e2b89246a413046c904845ea75713c45a653a989e62d129d3c0d3239d4d2e9a58708a74b4e94653850119614e9627984f719514e8e25d8d94a74304ac08d539f809e012c6aa539d81c245e29cdc54d08fd4e6625884b7040e07029cbc485080211ea3cdc79b0d954c5e25984b5086e0dea39cc2610e714a761cd8360a45f0e6c90ec0ef07f947ee91782a0a26738dc72484291ab53c3625884b30112021c2984bd98b2218b48bf49918c4e4a72449c48b090e2f6226fcbd709122f9220ac04b082a3b5a231c4df08bd11062a8855905191056027804d1e0a3bc422084e109c610543338463009a3bc477d804f1e0a11042708f0d1322224c7844f0383360b424c8c04d1de234a4695804f1e0a1104271841526aa23ba20ac04f1e0a0134778844109c23c3427184631a5634a42ff862505ba3bec77689911e12105478184bb110d3c2e16e9395117b16245654441809a3bc40278f051a5634a445e81e3005e066c785844122660492785c04f1e0a013477888bd03c600bc4778f0908c618843128efb13223c341cc853293231884449c651112523be09e843d024922f60278f050116021c45e8f09087a0dec0188124917b01347788efb04063c3423184530ca219b44494463809a3bc40278f05022a34ac69486292736118c221843d08823c24160819b058e3c2c0f181e7040648747868efb0ca222f447789b3132218e419182ed23f64692785c04f1e0a0de4231c04d1de2013c78284631e1604f48998efb1e1213843288f0c88c7002402e8f0b08c63b2c3c4d3170f113c2e9cc8629009a3bc40278f051a5634a49cb446380ba018409e8eeb1e123c2c231539ba73218a40268ef1009e3c14004805d1a5634a43268ecb021e1bd43c7939b22864e5c09e866ca737013c782805d00c2108421e84611e114e660278f05072e0e4c0448629083e10242068124a72f0494018935509c60dea220c441088a1852899c089010e44ca785c04f1e0a127424c8f0707923c2a9cac1930379431620090c4a72718745335391859a089488b524b89da492c272538f89a6081c56553638c364d8a9c6c33f0ba60cf2196c6ad065912062008480865b0cb48d9538b8572175a9c4c63922fd48b631b840124b9177e916920e8bbb177c2a885dc8d431aac35051b18b5212548d853878c62115c91cc67f2472194a9c2c4d90ca60d8c2298446a7071e043f653818fea1eac2d9537f86f2192c2234af98c6e2be29bec6cd24054dee27785b2a6ef140432953118432087498848078ff6201c8bf42a381624ddc151537981ba0a840589377a3da1cca91fc653247e13629bad17f0a8e0c129b9c5130b3617529b8c59d23814dbe1cf8360a6db1454335536b8f321fdc34253698b2215d41f485b2a6cf121c8ba53658326077a923c5910c5a1404923917ea4c7184c9a9926306294d6e9ad8802a2fb06ec8be5303a60620029b1c501097d4d86880917e8fc7164424387e30d1d4d7e16582d6a6bb096412a81af043a00d29adc7ab0b694a762c4929ca48f461c2d946618a5e32c232ecd4703a61edc39e82ec8a3b147492384ec820b0ff407583e28207040c08286610cba18529acc0d503014d5e0929355820a040c30a46e98ee21ba2388d34b0d790fce071871107e54d4e166822506294d4608782f3269f1d1c379534d89ae075a9a5c6f702314d2601c80df0d794d1e2628360a68b036c01c804b01ee1b3a9a1c18b26831c2c99fc6ed02254816902845e87c31dc438043db87b60f827e4c04f00963f2299ec5a30d4d1ce63658739054543f624e90fca6770d543b386dea67314d499bc08708e54cd607883fca66702042395331823200540ea532f8ece1bd2996c0950dc14c262b99308883b0e1436641d9831e018c03287250e8e1c740ec82f509e606a220ac415083a1852995c12901ee043c99480c0a60b) (ReplayFast.packedGroup 6 0x1fb43eb91b90a9106160c28063030d54d63fa87f30f6a1e74a9a55378b5a4b041bc931b07b60a341d182b1266954d6a6082df298947ce27b87c323e6351aa99c5a10ce254c614382032461516e2c8945aaa5f085c8be539ba7360c32a96c69129ea20042a087d6aa5715fc611552983a653123eac6730faa1f5c3ff87f325fd549e31691c6aa4b1f3c7538af8a9eb19dc347880129ea1ffaa91c4b30a5a3952986c3250b32084c9865521853216d2a8fcea708f554763eb879508f1546e2488178aa330ae41a0551785620a1aa8ac58515954bfe97f867eaa1f0cfca87833caa271fb4880911b26e9544627987d8aa1f0ac435844dd8b2a1372a86c32529e1329e2808ca6aa17080415f5509a56e19faa83c5a30ad954160cb8614aa0743348688651214554069608c62a9ff0de432585a5249553f62ca9108a33312ac2cb81d3233153ee28992c0a9f3033c14354f783a61372a7ac7d7232a1522a79d1f5018953c62cc917ea6c34d843f654ef819e05f2a76c0bf04e5521e2d09486a9d7144c2ec5225a44a046a19cc33929d3125494054e786ee492aa72c5a309c9538e1f283daa97b52f408d52778c9216ac93b54e1892a189a93bc49324ed537e022804309a50cde19b94d6a9bb068416954db8eea0ee2a6cd30502bd4aee25592baa9af054c94a54d58b4a1392a69c38f0d9953461639498a99f190c27254cd8bfe181c33547238e461c3aa65c05500ae13b20eac1d50e461bf2a56c58f29590ef61d583bca993074c3e254c783260782a62c58f09ee18bc26d54c3a3ee060aa60c4f70c5e1952a5fca8725822a3aa5ec6b90df90c2623f854d061152ee08a8450a51b071c94646bb8e3a1aeaa5cc5a30c8e139aa5bc3d5052152d60218041049d52ce2ba8571187d52c63258790a95f03b405e54ad89ee16d2a55c221235552a62808cdea94f1454a52c64309cd0dde02b837700691e063c087c8a94713dc66554a180a601440be549f82a60c42a4ed19f099e4454269549b89a64e3c0de51bd8b5a46f2a4cc221066a0c5a922caf90802122c92287fea92f1eec3e454958572524e2c385daa4c3086493054918f5a1eac26082330b69523e06583daa91b151c8bf548b8af2187426051578756455c9335483806a015ca3c5235858e48d2981c50126062f62396c1d30e5a520a9adc5910ae22f64280935aa91313cc6a35487842e161c2b654858ae213c43d39482a4ab49548bf548389e2351a9fec13127f94f9620293e4a5bb12cc96e4411892210428f7c67d23dd442633a9108a8b715cca2d4461826a1182002c04f0009451e0989146a6a304cc9a8451d8c0e14721a6c05706991fae1d587ea900f18e440354658722519226fc89309bd4d160959344a6b304dc9ac5339874a4ce232ec63d0cb9043601d810ca8f70b0ca3d54798b4651e29c4c591271152060998112a8ff04cc98c542f81b203029fcc38b27f102d606c80b4a69b07c49a653d783ea069291bc62f246d064625781908da312bc368443f827a10fa9a3c3a3268d4c8e1039322a6e7080ca174c6b83d631aa9b1c57126c54d962a993d6a67b16149b9530f81a64c3a62ec20518b94be606c92f8a5eb039497a52298c6a48a294dc57325354ade2b992b68fb318d43ec46d782521b5a3bec6350ef91f4610087d08f8719e43e1527383fe4d9220ac0490829189e323933c8aab189c93942f78aaa0bda8a6c193229945060219140a8fb16b40678290900f0c8c403915ea8f7083c1918304a8f3191c9255109895644248d2545ba4d24e22165c2cb28b551de23e8ea70d2d51d629c853f26190c4e0a98312a8e72eec607832115a551c610281bc887f10fc092546f871a039435e546d8c4a1342a35c02f02494ab60de92ad037d069e0f884bb031e069aa34c61f099d519e2488448850b004c06140a784460a14053546583fa04ec366475d8b0e17621aac03f0eba1b340068354a63715842b583e28dbb4c6c36e46e18306451c384800f0dc1518e1978286a49b493429654618e6e1c3a343c0ef017902ae1048686815302ac054856ca8bf0f0c2b6545d81e208242e882bea8b70b2401a5459806606faa2bc57f07560ee23d9c6490f6549be33e926ea8ab0b2416591a8a27748d489d815582ae05548c75453a31216daa28c5fd0c0a19a24c7d2f701f6263a999d1f50dee03040078118851f02149994287851e1584143544f8b2609ba0cfc1b1033d51368c78621069218541668034a897084c3ed52e181ee4b823cdc585099d143e07a810e82131e6c28741078212041aa24c2450ad9511e1a39420a88b00fc1c391cea887060ca20d32d0e1150fe1cb808ca87b04aca05543b809e4df299dc77100d9197e1c591d08cb7197c32d9354a6570edc99d942484b30244995424f849e156412c5439809e1b3a9fdc39f27f50f861f08368a86f1be4a1ac6ed264f04a499354338dfa1d8c1b2498f931e0462a18c2cb227d1e260ae810a88c31e2423053f586d24fd41ab542f89c2078aa16c34706c950ae1d28472a85318940e05427837a22f40e0534ba69606020a4c7030291509606f83b7016550560989414a84719242479280a8430e041b253cd8e8e1bfa970c12925c24f32371c0d30dc5507e04880d30181507628f85850bad506e07b9419821e505e376870b030138c63548e30a82b03dc8a354138dde)) (q (ReplayFast.packedGroup 6 0x5242f2861b05de0c7464742ef890e1a443ff9195241a30fc8818b10829311d40a482ef063b440c59542ef8c6606ac23a852f0a7e1ffc3a588010f3a1cec0a484b904560c8c1618679090e1534a9681450286100c2009103058618cc191883908ea29bc44a8213261a52f418e82ef0eae1c6435b81ad102905261158475035618cc16186790986323c61684a90af614bc29f8ab910062004986944b2ae21f5c07f83ad063a05243a9452f8d121f6a261c22b08ea06ac19186890c660b0c33c84870d2254b440188010ffe20141ff8403080a10043d6873b0f3a1d2c36188390a9a051423b87db0faa2614297896f08a64a441a8936309860ba432a94bd246e071c2778aab15a652c456644c3a9ba130a297c86528ee246a261c96f0a5e114c2618351252126161618633064620e423a8985158e084c986831d0eae0b4c35b81a1102b073c0c847db854e19341978a230d620d023eacb4114de51dc588453f8d2254ec2438ab888eb0b0c19186330c321f541ff8a9b08ea55740d589c70a7e14e42bf917f0fb6206440a8a09100220140a08487245a1cec361896f140e114c0af93051389282e2cd94ea938b12449bf817702f6283c08a832f05da074c4e249c78a924abc33f91a709121fb45138a192202554ca9d89c692df18cc32986570a5f1944250849f01c60e3cab544758c320c8c31982c30a5e440c505857f08ea25ba54dc7e10fbe1fbc88092fe94170c8c31986190a5e282c0d58b05161a21ec9838487245a05043488b0310061ed45118a5f153613bc2898d4716152a6e2c4862529be133c56581b706be10640af80bb0a320232531c0e1054a14eea3081808a5f282c30c81ab064618cc29d8a630af2152454d921922da4abc3f68489220254ec29782b90b0e4984ab08aa529fe2aca54dc633064606ac30c8a630af2152493392af234e1fb42448c2722023064a9d95531535298e30c863314c6309490c87ed220254ecab08ab094c70b0c19186330c3214ec3148a0b03564c1ca4685490282242c4838c3b0ade057c05c935f05a60b5c8c781af048a183451cc59f2565288e15c95788a7718640d58633064614ec2bc8549160a25be90c87ed220254ecab08a628a93121c957453b86460b0c591948d161106ae54e8c85153a0c8c2a48bd9035628e42c8820f0fb625bc161863310021cec41c879d10061eac0a28143186e0eacab385e30a75282e1918a2283572a746428a9d166e25bc1618633064615245ec88010e7620e44018a0b195a54e45618c37261a512c2ba83ab028a050c0d59570953b0c8c30c945b0a911d560979208835708ac25784ad063a1d5c3aa87190d6e1c2c0d58895030a06ec6bf453b895e12b429d86330d721acc38781851b22368419d8d891b0a0bc4177829f28de142c35e4759906a1d6235dc03d0d764faa41cc04d00960bb23acc8390eb1288e30c945a94170c8c5ec88010f3a200c3d68633058619e4254861b26b64c0c923936326ee1f5c07282f105de0e2420084628a93282cab086330a92288c16183230c3252345058b07153a54042bc91031861282e2a48a23058618cc1918619291a5574505475d89de1d72511c5490c3218cc511952b2a0255845575501a4d254ea511c5492aba288a2a4c549197551de254857b2ae1152631982c30cf23214a3b82b90b0e55d45618549042e200c40082510f5a0684a808cad2a5e2cdaa80cc370952186c26087d709de13cc2009501196955d6a3b8c850c6654ec40187b52aee55d465655778c6654ec400944b10060b0c33c84a90c361f5c23b95710af630daa3bcc85147255dc656947715860ac4abcc32f067951de10783230b3230dc1d5858322124914a3b8cb4aaef083c1918633058619e4254861b0afa55cc561854910021ffc3eb874b08020c346318477220e1654abb454986461a448d2848b0a9232d2ab9c323058619e4ab9953aaaef554c65a5575966e264427785131a8e32d2203c407003152362bf8475a55e48643ea84750fda440488d948caae7442ca25880108ee1f5aaaec3192ab9524630d832317b21ffc3a588030b2215dca4855718cf2166410987b88a5f0c8c3448691234a54ec244852f156a554c62b556f89224dfaa5ec63305d20bac32b81cf025e52f2ab6c6330942127c1f883ef2ad60ba4175865903e250f2ab5c2f105de4742ab4c5ef08ee559e33c820f0aee1ee2a48d49128f54dde30d9376a8ef144ca80454d861a151c2a69476aacb0b0c18687c3041e272aab1d305295e0ecc1ef44c18c3615ec2605561819e0cbc15385ad2571557e22b849e8a930cbc2a48c62aabb18cc30c9546aab7121c9065559819e0a2aaabc14f00695556229937eaaa70cbc2a4554986f21142aa3c2c3064651d434095472a91554632585a709cd553e12082490ad91b1e363823ea91b5234186546f8b6a16cca378652aa9b0d0c8a4833e89d3166c2744519824204fa1b8c5190c96166c1b884e4a8971664a25554b89de13dc9608c96858b12bc1628712aa9351d492a55478fda151c88d915eaa8b0b0c186536193720c128f2c6ad23c91f563ea853b0a824d8433f54918a025242aa1c37709d955062b9867ea2cb12ac2cb91648103020415f528989524a24933553f86e60d3aa9ec05300a205d2a9dc32729e154e6153952eaa6f083c40345498922033ca9b41878fe6) (ReplayFast.packedGroup 6 0x52ea726c4f1261136862c886949b231fd49334d8981f2361609894189aff0ccca744cc58b8a15b2605c4a1093e04dc07193ee9813168415885d8980f18bc2b984f7247130162b994c5270619fa5f9c4f709e2334a5f3d52717b70fa48874bcd872e0dea5b1c6450cd52a3e2bf85eb0bc2484c9064a01a3064b2434987990bd6556a4b7d2d7264d238e3d28793260e1a543cc85e10a72492246fc49f06c6538a2cec489055b18dc8e3410997e60ab45ed896f08a6115c22a8459180e2a3c6048bf30b3a302c1568bdb0912238c46f8a010f3e1f243f684a324ce2ff40848c050d5e147c33641098b2215cc2db85b303f603840844a8f98122fcc50087ed24ce2ff45478b63180925be5f9859d18160ab45ed8637091225bc60291c7100a1b0c24f8b6387d22f324b7cc0917e6167460582ad17b618dc24488e311be25bc24f84a101c628043ef87ed24ce2ff45478c070c32194c32b838f03fa04dc8e84a8f8b0a0f94357851f236d28065f9859d18160ab45ed8637091246e4880868f0a8a1f1c5f3496f8f3e496c88086190c3a1a3c6038bfd0b1a1664357941d05622a3a2cecc0917e60ab45ed8cad180e115c199896f0a7a15cc2c08c051402167435694950d4a2f9c1f284830e561f1a4b7ccad180e18641568bdb17e619fc4b7848517cd25be6568c07055a2f6c30c8bf308ae1fcc3ce87f70d862d8c47188df12dd32b61998815892a4a9a156cb6318120ab4602847518162fcc31c8bcd0fc62f9a156c491055a20546054c458d5a375a156cb630c720ab462287ff0d1e2fcc2438be6988b30245f387ef232a2f3490c85e52ab62fca61fc36d07b523961999280855b0ab460285910b26302c93b8a8e855b16341568a8f0b32302c24986ad23810ab615680cf0b1a0cbc1589230855b30fc0a092771816033c2c68545055a2fcc472828d063e2f9c243847d232a1ffc3d78b6291cb033c24888e111ca088c10f931b06e6555a61fc58d11c2239424880cf05620cbc146828702fe06641118cc52635309e100819904ea077a481c6410d4d1bee37d872126611c1e4818d468beb19dc90f84010be9051e35c8707028d306631482da968318a493e4ab1a91639349334a0f8aaa283c888835d26212a9607b86ce9543085c154917c953b0eac3dc4a4b8962548a516c4872459282e2c28a0a89bb18d426e4a278656527a511c57329652866898808d00a20f6a388c04d0e21285602b944c941f16242aa81bb04ae44441ae80b90595282609886ce938f13cc66849c58426458c2034985865e465a486c559052122f632394e4912b081c169486586ea492a41ac6ad236510ce027804b0865205635693708fb71e8424f47d5a3b2101a382c58f0b6514fe1908a708a33499c9c1948888eb0ccca114407858624321f3c4a925fa4dda1d4c21306090bae325954883a332ec2438c9c839f393433f41ab8432077a0d1c34906c1064631288bc82931bbc99340ff864618cc0d5847501fe1a448d2853f090e122464b955318b103fe07f8679058620040a4861b0c6612a43eb83ff039e15f43ea84752ae6100455083e7155503fe16183230ffe1d2c0e7820f061a19e440081490c3618cc25487d701fe15f4a4887d50e7620e440286c30f3a200c23a81ab12ae2ae46168c9d2ae202641d481a312ae10840c8840682931f5416183230ffe1d2c0e7820f061a050431988010e7620e440286c3232a1e743c2814908ea06ac0e8848705d6146448d8c1f08ae43140af8363260a1f1cab6849f074e312c1f2864f8b3e0f7228cc487243e443455542eb86460b0c0e7820f0ffe1d2c0e881ab090e1f5418681410c66200439d8839100a1b0c3ce814908ea19e4210840907ce2a8461f891b02be4c1428c952d092205dc08a82eb05da193c0e9956d188a53ec625451985860c8c3ff874b039e083c1868475162218943ea8aa10b32246c0a181450356121c31988010e7620e440286c30f3a200c3da85e5080655a4a5e896f1896194422982d305ae351c94892730c0e3114264879087cf0c8c16181cf041e1ffc0d584870faa18cc400873b1072201436191950f3a200c23a86790b060eac906910d0bca17bc43287b912de1244aaa91a083a30b0c191863310021cec41c88050d861e743c284750356255c6478c2d03a23164244845712de127c25085e507ce0fac218956b287a0ba40f8865883a3073c23a8c2d0b061f5455c859905860c8c3ff874b041e0c34400873b10061eac0d5863308421464a7d8c9703a6442417482ed01320bc438241a398b2122422b896e8323200c3d687ff0346064426081c703a213bca588c968fab1a24326832f2a1d1d6606781748ea705042a646d18bde48322a6c32f0a5f12448944519993a16441f4954b0b65073e3ff874b029211d40d583230c660b0c51684870a3255944e581450286084c9868a1510021ffc8ca920d080627843ac81cf05a606843684519829211d4516880110061eb431982c30cf2146452184a90c361f5c2008a2113c218a416982d70342450416481bf040e554452584f30982285228cc14908ea06ac5168487107620d441b82c30c660c8c400873b1072201436187ff232a1e7450a921f241a28841ff85e512de0cbc22989e1252214641af92210679130e1f485750b6d0eb62c885b2863b036c8e842ef8aea28520a4c4750356)))) (q (q (q (ReplayFast.packedGroup 6 0x332c6708ce30a0e4dd618c9178a6e312cc0e9935f99062d2a975c10903a62a5a711cdd525d6388a66ed35f1b2d271e65f84b109660a144e38cdca5e34bc41c8838f1c794bc69788e4aa6c712c425a929ca6bf360c26b8d9ea6b736cc9f58dcaa687389425d8db482ab0554a4c53319192267c0e9886c9b7b395471784bb1b794c0e66c8d9e99cb15943088ce4a60314fc58051e78ab6158c8f352eb84be37aa93bc3a52493082465c5241896212dc65552359b0e08cc6c751d596ae47544f151618aca154c8b051d586322c0289dc55b0ac618442a98b01113e44ec4f14e0b9a0638141db8e0a90d721ac4368154a33f33dc6c382351b01464e12a81bea2ff08048ce50d58aa6159412890d51bd1457e6ec8dab046a33fa884c1f503f236a286ac5fb0c220b546dd8e150466278a781c4b3096a10f41bd4e3b9b4e12ec6e54ce78c1e17ec20f4ce582aa0c5266cd3a31b01248630889210aca12c42a984b70bf60b549af92fd231e02e412a4ccda69e0bca25fc37b07b1073e0e784be831703840c54cbf896632fa660c485192132fe65f850109e2338265fc4b10966528c66a4cab840a06fa64dcd9f27aa361a641c6110bf60b5a639c4f31495318633483a52359312608093da986b18bc30d84f32482136a606cb55168613cc5a54c0781b62fde098818097730e848ea44dda2ea464c26e48dda136418c11a8eae8fb7162428a94688a57100498045298afe186427b9381243110e6294852b011901be2fb85fd149d008601088d8804b1864603402389de5452010c8f911aa2334010805700a20f6c010845307ca008c242848711a223ec3248409149d008e5ed87da8043114c24188d911f223544668a8f004216a45dc88fa8043114c46c88f911aa2334241805700aa008c010806f004a01448c18bdb0f42127c1f283e907ba23ac46e87ed2372483c468848f0872550c47d88f1a2ea042246ed28524ce23c446e851f0d5e0f125edd1950fde48342f29218977316342cf868f17b623aa3fec62f0ff92e862d1864729950f162cf8557078a17525a6c39707420f6259ac517299d2b46568848909163202568cc5f090e315a527c05300ae1142507c63503a646bc193880310021ed439d910909b926e6a5385890a2a49cca3449a3892e40924d0c3cb28bd25b602b943e850b326c1438285090e1214673847518e50a165a6828516823032142c285149e33944b689a1166a339a4d0cce5050a293c4b6831f063226e43f691b9284631cc9078c4892db0c6410789b90fda446c18282c317710a1667282851342339c4b69183189126861429561092a0ccc313833d17722b4466c912703a6125483d4285850a050491a8c0d2ac226845684285850a33924d0c32117710a1662489a31342283c8ab8ccc80db01b436687710dca0a141b347bf8b2e1efa59ac323177128de18c820f064a16643a449b98d0a15fc624496d8f5e2ee24b5c5e70d010a1e1438c828a9718d434b4287850e32fa29ec4b30c960de42d282eb0c2a13b49aa8f0287831fb4342430b93720c2a143cc3505b64c0c5fb8287063228dc1e08b34850f0a1c29e847518c114f6200853c850f15fc9818bf70bce187459a8cab266228dc107828715820c1229ed30317ee0a1c2a58ba0878325b44b590d50c3a0ccc9818bf70cf211d4a748c61174218ac20082c325110eee1e0853d077532e625984b10a65151e2bf83bc85b70b6c2bf8c3485b74c0c5fb82db06322cd451b93310a8d32ce92487ec8a8f4c0c5fb8cab0c3a33045d08639058638ec61a948d19050b6e660930317ee32cc660930317ee0b6c2a38ba122be2b063fd87f90d090b6e8cf8cb919824c0c5fb874905b61fb4880927722fd0b6e9818bf7041e28dc10982db15811d263a493430bce4baa9a1d17f0bc21d228cfccc1233e2e82998c96d12d6283a8cfd30317ee164431c832322fe1ffc3a59311146e1fbc59a896d12d6467a988c31928f54c361919388a33f499c86aca0f195538ee9818bf719670c8c5d047278ae61a02352c63926e90b6e59a8aa11c7632aa143c31f284631842d4930317ee1254a7486a50c4e2e842fb86ad19660c8465f8cb9158215ccab080cf146e083c18c82db21aa0a4c30e8287246211048cf8caa85b72cd42bb831f26062fdc3148ba1092a53a4067860705b6068411e8727223605ec0a087a88f7f0c8420381d30f7e09aa981c153166a4bfe163832b06214bf610381be844b0b341128316a5cf04c49a152d788024b26245863724b94ace1ae949a90cf09a443352a7813a00d2936d26d08f94a362bc92e6a4ef18e45d047518be617ac192875122b9435631d84ab21aa100464150d5858619cc38987ed0d01248631489208f8b126c86a46ef8b2615cc33f87f522a60a643e2928d26111ade37786b700ba043a39ac1f305421cd438c86cd001606923d6d26703421fd43d6948a9b231ee46c851698c6245a292cc1950451492e2c3938aa45b48b4084515ba2b646f291bc7f50fe61ed43ce951105be48da5f6cbed01fe2e6291fc4f3247d492688091aea48f4fb437f522d81fe2ed2909d1b924b148265dd80ff181d46de19291b6a3b30dcc1ec418b826e062c8e0d1cd05e546de10987f0a32f083c3d4516d8632551a8b1c3250d2944c653f832315254436149828ca0b318e434b4d119a224162884c2ed06c6) (ReplayFast.packedGroup 6 0xb5425884b5253a35c229dc14f0a7535c616a80bf0ab6158c1ee8d55896212d46a9c39306c12a960948aa49a77156c2b183dc9a4312c425985d12359346e25884b526dd341618c8680815b4d8c022855b0ac6183c30884b300ae441405683df0886042a0e7c61d0af2073a672d13319ca10942138d5499cb38d42168d589997014c0808cca997f198c29646d581221b525dec5630ab60f7a5d8c3971e050b5616a8d3a8e731ce4143498b80a24a92490c12b01f64d2a435c6f710d51eb62e993348e7312c425993a489eb173429642d585aa37cc0fc81f51bbe231c6d942d58f5a389c6f9813305aa354c07b810f0de213d438d898a89eb03dc0258e271be604cc01d84b3096a1bac37886f7239e0df49dc83811c4a0dec210811d05c613d46e542d58f5a389c6f981330076014c49082d50de22ec465f8d2100921b2438b87391b6651fc0878d7101ea00540d28ccb177a3412665c4b7096a010495347398f5a389c5d88921197e348430885fb05ae231c6ef80491be604cc01d84b1096e0b749cc81c31b9638b41158738997f0b543788df328fe05846b84bb181c6365216ac7ad1c4e1c6c16a898b81ca03645d88ddf1a42372c441c20104f2467216ac7ad1c4e24846f981330076180c2ad85530bf6473c027804d009238946e58d2105aa022c1cb8399233a38a4716866b04f219446ef85d90b620a1216ac03b0f5a389c4908df30266473c0248d21009e389478183d51c5238ac24b804d1b96220c30884b30bf60b52490c37d071a0e044908e288f5b320c4c58d7101f237cc099810f0dda1c2c6ca87ad05b2377a3d6c8c7131635c407c8df30266043c37987470de21c6c66584b305f21eb419a8e2f1c5a4d6c2e985012751262e6ca8df3026632fc06d80d51a0a34840208051079e31247158d5313164b7a65fcdf3026632fc0c04ccb896212cc0f481fd03f238b46ef85d1074614c265fcdf318e71c2c376948098c302440584bbd84723812287c0410136143c8c74bb19c4e12c425b80e501b2037c6ef8d211a0a31749828db3045631aa4c5c421096612d4213842d1c522f3471249219e063892463c6110bf60b5c98547ad8c9a12c425993c51c5d14fe1be9249277114ee0a8918e862b04dc070853b0541086e06a80e11a35055627984f1050902ae25984b7190614fc3d680ab0436371c0f1807d02aa2c0216cc0e10301086e29f825b0436320c18a40ab8f5a14fc64182d901560c7c2ad85650c22071c17382df05222c046a78161062d1eb610d8c8305b202ac17d91d50f5a0b7c6f847ad8436320c17d91d501560c7c29f855b0aca371c19a8bb08a7f320c16c80ab0a7e12cc25b81e70436320c16c80ab063e1594308911723aa4bac6e3421b99060b64055831f0c22086c98080ab063e320c3d685650aa60a9c12847ad8ab61594259912d26160a2216ad12d05a91c9e2da91890e4d0b6616c88c7177a0ae43d648c785b212cc5db88c71506165c2588baf178615e414986110bf613c42da87cd0eb6522c0d08c72918f0b6415387ada482332a16cc2d909662edc2588baf118e2ef43578bc109e61eb449048c789662edc2588baf09e2231c490c9211bd202ac18f855b0aca0a246e9825f1505231e25987ada25a332a16cc0ab063e12cc25b82d903ce388c54142d981560c7c301855b0aca154c2fd828909ea199c2eb8c60815712cc16c8bb709622ebc65f8bc313161abc5de84f10f5a0b6465f898b0d5e2e9446388c90cc63c34490833b0156386c6c9498b89620b6465f84b31782262c9e289219242332e30885fb18e5248646489212731262e25982d9176e12c45d784f3178632fc3d6c7ad131532fe1a182d90c06184425884b70bf6332c3338c0d04120ae465f4ccb8bf612c430884b718c20ae415d8cbf837e31ce16a8aee98c312cc5db84b1175e31cc5e04c0d8c0612c425985fb18c2199a19ac4b3096e08040f1415582aa01542ad8565066a475c0aac61102a926c6107936089eb12cc25b820303c50b6616c84f51c0218442fd82d71361271e06a89b39332030a4d8c32f14e12676048937893374f8c4ccd1f510d71c240c044f599060b642b2855309660c5453882a704a244b427a43158aca18448ea925f10d60c524c5ce1f0676435227ac55b0aca556216cc4b3096e096c0f384f51baa0b640e984b31336096c9988ce485b313d416c84b3096e096c0f392eb1ba913d616c84b3096e096c0f384b11316074c6e4833b1332300c60b84f50c3a0684a428c110d5e146460a49999b8226646e38611096212dc2fd82d70386278c1198da6933315942a9822b278617ec93e913a93170b64259899f1336339408442d99332262c16c8213058612cc25b825b03ce165c0e98d471b8637243d887b706761d2c3628dc11b060c3413980e128824d624c5d37113152666259935e931712cc25b825b03ce375227ac5650c22154c2fd8dc704a20b548ea42d98c0617ec27784f50cce271c2a9855b0bae0ae49208611096212cc16c8c0c89eb096c30884b30bf613d4326898b03a60b5c5a5498b896612dc0f38dc31b9207f419d8dc11b06038409b82f9131347340c044f5896612dc12d81e7096232fc9b88dc31b9207f419d8dc11b06371c0708137133226244d88cd5136633ac27a9374931313cc27e898913164dd466b4999997e12c42598999133a)) (q (ReplayFast.packedGroup 6 0x4b7c679421b815a0d44301860f0c22182425985fb069a0e5c20f414b99ea33cc07b814b085a02b41a38302829733d40a58cf1043634240728cfd110633ec67980f700ca365467f421b9a1a052c1e78cf0829733cc056834719ea019c06c80d71a1233f465f8d0f029612ec4638cf8829702b41ab87670dea4c9a04cc06701b6035410d8099276a33c465f88831a1e33ec1e68d0709ae052c67a80ad079a341c1a383cf19e6343421683e10dad052e06d809904364ed465f8d0f01aa33c44418cfb079a341c26b831700a231240a54317815a12c4259804312ee12ec67c414b82be026610d80e301a20264692809b1106373c0a584b7096231746db8c6b045602f20a5c0e30132349402880410136463c07a80630e361bc40878d3e813302b406a80990296348c1a3821b197e349c25b84b118ba345c25d804100ce034418b8053094e0e8409e808d06ae08043af8d190ed24fe2253c0ad06a2339a18bc0d51a46035410d8cbf1a4e035468980ad0436019419a8d1927f2135c3b7872526263472181c06300ce19420a5c21b01aa02641ca921d0ba634a204cc15d0f120144020809b231e03d410d8883197e12dc2588c5d00b6018c0338065015a00fc301855b094e0f3c1e68bfd062e38e46af8dd31af636ec677834702da063c6a286a71c3e02ac345868d021e1bac37887690e061acc38d83650132025c89793eb0856122c3dc84bd02960c0c38a4317896e086c2588c5d0f120f3c1e6850f110602b4301855b0aca18442598d671aca35246b993f9031e05b426b876f0d4e0c5c6b781090e4a02ac192934c8a1f026c0288041231e32240b6850e9913183c308810a8a1f033c25b821b0962317465f809b00a201048c780f50f120f3c1e68bfd0c22180c4418063015a0d442ad85650d4e0c5c055850f1a7a37346da93430d6b4fac38d93b28a1f0144020809b231e03d410d8883096e12c462e805b00c6019c0568351068e1ad46988e3b0a1e1bac3b48c7f06c9143e028850e8d6b02b41a384b309ae4fe4084876b0d6a36c4192832314f51ad6056803f096212cc0c784bb0d6a05146444bfd8c22086c441805b015a00fc2b284b1096637446dc8d791ab638dc727818f068e12ec26b93f919121dac0b686b5062e05145fe4cbf874634823c4c09b00a201048c7860f0c2204540854651a866046a0eac1d50231086e07080e301a2183c308821b1b8e378c028809b0082463c32881150f1119466998d4d199635a40868d4d079e379c6658d6900a2010404d918f1a6602b42b28553093237946f583a1027a3c0c16a940f1bc24c146f4913d1b8250049fc87630de10b5e0f481fb03ee0b5a16ac4b109660b5227ac4b1096613d216ac5cd197d02b616a84190159118e07c914688c30e048e74423870a473a056c2d51a3602b216bc5650962154c25b91931b51094e01d93b6815b0b549b192f104a612c425a8d931aaa02b416b8e4b1c82343c9d880e31a8a0d8401d83931c72013c23186c91aa61bb466594011af50b5e16a8d55015a094c6c9936325e212c425a82d71bf237dc67f8d35093a038c01d8361072637d402784630d9210a43768d4f2802332c6b542d785aa355405686030bf619ac1298d9326c64bc425884b506c20e4c6ab82d71c7a350c68580e302ba1b3c07c8d7685af184425885fb0ca20a1c24c849d275e3424719815d1aea0b5c07c8b0f167e2ca4230857b08461faa6abc2d5096212d42fd836107264d8c301866b04a6013c71a8e33093a35626aacd5503f607f40fb8dd9118e36aa6aacdfb03f207d46f488c71b7502b6056825301b60b549b192f11aaa4ff46a24d5585aa4d8c6ab80ad04a6036c01c8d9325e23554a1d8df49aaf02b430185fb0cd6355c6ac8d429aaf02b412986030bf619ac6c982d526c64bc46aa8d571ab319441434d579aae38d2056c2531b260b549b192f1096639249d893af015a37e40fe8d571c6a441422193451ab1355e0fe825301b600e402793b6815b094c16a936327624ebc72480db0072364c9788045093a37dc0fe80ad1b9238cc02786c90dda156c2b193271aae014c62483dc9b93094c16a84b3220a110c9a28d56815b094c16a93631c92036c0578d751b9238cc1ea80ac9b9303e4a1c4dc781c2036c67e4d9b809e01346e64d93827204dc6fc47bd83d246743de4d2581c634926b8c17307b1354e72593e11c71326e25993c71b8e05542808b448eab0b84970471181f61d52129c2d51ae2345425884b526de4d8c6cf8d99071e34b46a98cf701be094c38881331b151c466e48d811106360c0268d9f03ee00f402286c90dda1c4498c8d628e23220c6c18051096e12d40518c49006a352c07a871105ce059c6c942539b32354c67b80df1a5a367c1c78dc91b0207dc01e8051008a156c2b28553193617648cf8253105a366c6248aa51a95366e4168cf71a5a358c9de86d91b361b326a9cd2d1aa6366e09a84191b35354e02884b5096e011404d803501ea34b46cc8d9f1b9236040fb8d5301ca361c4418d83031e043c378871b034a08ac9824d539b3e37246c081f71b320e3c6a98051096a12dc022809b006a03d43678d2c9aa712c425a804f1aa537266cf8d8b26c6180c2fd84191b3619ac32888c70ab6154c64d85d90509371e25993ab278d36ce17192e09b4f03dc6cac2e326a1354e6a98d969ae3) (ReplayFast.packedGroup 6 0x186c19c8971243214ac3f6892922021024ab78963234a48dc4574037806e0c7c1948820806f14bc11786b50c360ce431684b9008a01f403f82c7006e13bc29985090ebe194c22987890672102439a475f8672121c35a862d00f6011403f87df24260ffc3b7841f2aa611ca284d21f246645a201bc821067208bc35a84870a5e186c31684a90cea00dc40c955b24261e543cc879f0fbe1e143eb880522ea26543af8457239243148b48657093e10cc17283810a12302a40cc3390d6a18b411783ff08021d7c412881922ea265240cc8010f3a2062412c6b5045e13cc4ca4821867208bc35a84870a5e18b434988010ffe1e748ca955b243e0ffc40c84ef09e61d7c4ca48198c36011432984530f13107c3b7c629112d1d7e19c92c10e6b233c07f88a6858f14bc91582c7112d14be1178339090e15ec35a862d0c36152418f822f22ae050419c918322ea1ad430d921529561cd407f852f114d1cd60849553119d1c46248817a8d6b08bc19c8287135a499c3f691b92202254c2438793028222ec34888ed29a22242345c5eb238d08be35a83390d1219d403c80410086011403f868b050e260448b862509a61714358856f0b120a141fe822f10611a2e19c80790086011403f868b12c2189426985c512e2155c2c4896707fa186441092a10fda4404a93848323791a2e19c862d0d6a1a2403c80410086011403f868b0c4a134c2e286b10ade16241fe8711123a205c48886192542164498487f30fda0a4c3ce910111ba194c24b95268e2319d40208043008a1c4438a89a5045f16441f48eaf20c643a472185b3076a08bca4b47158c5a011430c92850fe61fb43ce91b90ca645a4229841f07fe1024aad89248e2320dc41592850b221c0e1f493808d171ad419c807d00fe241c381868b0a66261c30c92850fe61e748b4955312591c0e483868900f201f403f853712f60ff41f486b121f11ade24395268d6b0ce4021804509de51b44c088b301fe1a3646d903d11091a2e022804328da26041588339116603fc8bd88da8ca313bc28084f312664b0433045c58086011431285c38b0a134a19cc33911fe22722afc237209d0ce68928339098b01ec022807f0bee1312287c82712f5113e227921e89bb15cc34244c58c0a1924239841e88fb07dc1c5934488f711ec23e8401075623f225ec1371ec10e66067931b28f90a8e24a921a850318649c342738b0226c20d1c61b247d017615394b480b70154028856b0abe0a4202cc0e92a1500360068fc900b21614287805b1f9a01347d682a3001a01642c291411f4a017473d83b71032242411a84bb1f6617147ea405b809a3eb4151800d00b216148a08fa500ba39ec7e483950b96170c0d18fb31faa3f1c11a84bb104901660248ed51f920a0402c8fd5097a09ca02cc05b0546017473d8059001a012476a804d1f5a080c26284c71f8e3e941db8819046a3ecc07482be84e7016c151805d1cf600344168913076e3f1c2658fa504723ef202dc2a300ba39ec0268fad1f9245041398fa51faa12f44be89130976016c0d18fc68547017473d800d009a3eb47e485870b1209cc7ea82a3072a016c7e684bd12250a8e006858900923b547e481a31f8e0a047e4804d1f5a00342c3858904e63f5402e8e7b097a0edc489405d801a012476a804d1f5a3f241e68fcd00ba09342c385891f4a09cc7ea84bd0ca225f2139c20307321384298405d80924c1476a405b872a0e4c7e683b71f8d01660248ed5009a3eb413c8fb304b6016402d805d00c209cc8968fa5054608ac39a42a3809a3eb4139912d1f4a012476a82791f660a8c1198fbc85470a8c13980491daa01347d68283001a15447e48829105a137441f86a712061924419914309ee3f5226ec04d009e1372151c04d1f5a09cc8968fa500923b5413c8fb304b600342ab800700b6017c6ae8d5b0b5e521c9828e7b046a0a8a139c04d1f5a012476a82791f6600342ab8fc91aba356c2708fd504e6521c2c29141260a3e9473d8235104a194625d850f9f8e138e1c981a284e73f240268fad09c23f540248ed50506189c7e182791f6609cc2d88281879a3f32139c8b713520c8c8bd88e8801b012476a804d1f5a3f246ae8d5b05024fcc0cc827303bd002602c800d00160024003805b0d6e4c7225ec4bd0b623eca139cfc9009a3eb428784e11faa35740248ed505020de42718d5b27e6082c1eb83cd1f9a08047d985d90b62217c49a88b70c7e09cc47289a884e7012402683270b3209cc8a786968a1f3f240268fad050235740248ed51ab64fcc0cc81e68503012476a804d1f5a3f246ae8d5b05024fca25ec04d1f5a012476a8d5b1aba3f2425e8c2727e512f62d7804d1f5a012476a8279040203a415f824b1cf6012476a822b000e016c02f931f1f92002c6ae8d5b0456143c9f982410979143e1158249097b06947d24451807201249d343e1a7ae0d3698a947e85430984150431781b251120a5c0991a96052c0ae814b0132018c05683510c1e184425884b702160c5c6968d1501ee036406b8d991b0e317465f83351b024c0c35a8d82862f010425b84b51315052e0a5831701be02646cc43178296037406980991a2a361c1e783cd013232fc4418cdd1b3e365c6a580ad06a2180c30784b109663674228842d18ce231c66c421b884e1c420a5c14b1a0e33d4031821b0842))) (q (q (ReplayFast.packedGroup 6 0x6c1bb48258036520a411c01b28a90b2e00d82ca9043006c50a481f80364d7240ec01b24c5206600d92dc8823006c2084817803647ba409c01b2441203e00d91908fd3006c85d47d3803646a2205c01b08151f2600d918e806b006c01a408d803602323e0d131064e0c945b347bf8af2186c9339237234d1eb6090817c8f13006c932861324c6445c0a0831f25251dbe14793f68ec7006c1d0916a8ebf04b408c4461809e11823acc88327e50a8606b82a08ea3121c50046bb809a1aea373c61d0dcd0c5e02483168e93160468247358b321d42398c61918091cb61bf942c80b309e402c400984720022207c40f2a7d1c56314926e801b012c00646bb831e1aea373c6732511061e33b81868db3163c39646c78cee4f921aac48724b902cea17849b298501e61db83550db202cc003801300f1118607184608d4304a407b842d06ca4eb2346ccb32431194602b80530c8a119c204844c8c8f15442ab83dc8c83063c1f045f5826631cc8a243658dce1d8c060801306c9177e1a3837f06ad171606d80e31d5d169e20486451079166e3168635192915be1d087ac8a1f0e1c1c790e489a300ec01c8e62898b18c422b937688f7028c3f4423d8aee083414c823c876b006c3038613149e54fc01a42db825e046a14fc5850a3e51a20f0c0d9018901fe17093ce80fb083c363840680f300fc1db83872485011630c9308803723fc00d40418c0e289a00ec6410d41006e022889d00361aac19984c529d1006e022889d1afe0104446801b1086011444e801d00fa01fc323864103c22224448853523fe21ba021c091240d010602080430fa6011444e86ad10de225c022889d053e203c03c8870853f01f400d801d03be428c83a82df066642fa14ec2130f7d097631885f4808b01143e040798082054c0af4045803601e402287ed220221248d788a0808b01e414e85730b22499c12e88030f56006c02180451092241c43b946d0aaa13bca90881684bb011403c829d2a82186448b93e90bc21d7a03cc29d0ae616bc34480790082010c022807f07fa0b6c1f4847b0d62418c757825d0fea4a1490c852f0d0a0a7c4c082390aaa20c212ec07900fe0a742d783fd00820b6c1f4868908f61ac4757804521d20ed402190631c86164426885730cea006c3d587b90b6616dc27784bb28da260442d825d17b111ee16d829d0b2213442ce801b008a4fa423d44d187d215cc00d8043008a200c3ff87ab0fde16cc2db852f09de0a4ca3694b510b60a6441142db853a1644344804509a20b6c9f48929058e2512268c01b10ae0a7430c95410fda44048d788ae88f7213c8d788a6853b0a74446829d09a20a1430c862d0c52006c42e859908f61a24021804512ce486438a87ed09de4404a36868f12f6122432844d180360a7442e859908f601149f48933058e253a14ec8ff0036210c26888ff0a1e11ec14e856f0ffe1fbc90c456fa35e204a14ec8ff053a08342cc847b0afe19d4254859b220e1ffc2b7459b875621fa2b7d1af10dd143e30e829c89a3010402187d288f723fc43b43398b362cd2194c3190e910a7e30c8890853b17144424289a38e0886398954080f7187c268405d9e723e0c24e8f88806f18e48b6401f8b2216d200dc47b003600dc02293e9067222cc45384cd114222d42c882c71155006e03d801b008a00dc9f481250c4211ec19c8079003e010c03e807f00ba261ca3684cd09a613bc28a89a50aa215642b7858922560dec2c88837053a23d419482890526088214ec591261a54dc40187ab053a16d202ec0370c4211ec14f850f00ba0ce42c880370c4201149f4804309a6162440e8817058e207a287c0370086011428784cd09a61624415429f88f60ce42c0829f0b4e4c4418c8ac08b4f00dc0228735099a1a3214fc58100f6006c022803727d2049423d8339003e010c03f85910b4e0c64346946d0a2a13bc1bd829d044316d43e4910104410a760208043008a0a7414f8233046e3a4473a8e651d260dfc2eec04b1549169e19c85910b0200dc310807b00f2010c022807d00fe54dc346946d0a2a134c277912b0aa215642d385b30b6a0a4c144832911960fa446b45a78f961fbc342447b88f6169c93388c08b4f169c93389708b4f169c3ff926712b2011401b93e91276465490f891c8b4f0ce4022803727d2177c11085a7067218e401b86910f5e471c18f8735166a145c15886af0ce217741e684408a5f187490c447b867214bc31c8037008a4fa43f69101044211ec3ac875f8b22177c347475986721fb4880893312ce122434887358626239a110c33900f601e403e807f225608842efc5df1252121c4924221867218e4348869322ea0c7c470822128f911ee297807b0036011401b93e9024a1884321851708f6114c35ac6af0cc911ee35a8037008a4fa44948925067218e43f691012372121c349847b063e05043ac46b5806e168459a8363067218e43f691010fe61e142ef8691085e100446982b122f5177e244848b128914be01b804527d21fb48dc88a7114222bc90f88aa8a1f143c411405d80ba208a284c48b0bbd0b1e1d59244806f00dc35a8339114203fc465903d10ed08be0259226806f00dc35a8339115603fc469903d10fd00de03d807f045e1ad401b82c708e6114c30d83390c5a142432987e10fde48644b8450989de13cc9608962858f) (ReplayFast.packedGroup 6 0x1b9c0c38c410e92444450b440b81c2116422a91d0858b0eb42bf81110032008c309840b058a4a0c2188ca2858b044400c80fd0046105c1ff8b2d113e2bbc58082c3028a1b9c1628b428863305490f87990fee499c3428cd50632444452b440ba50a1fb48dc921f227e2cb21d6c0230c2644fc5ab42e58aea0fa438242c58bfa47542c484d30362216c20541458afe4dac90f41118c26289a00cc02308122e34011840918b630841d58943127e250463e80fd23be104c20b861307fe2c7c1d687f30fda46e423f8141103a2f8c17282c50586050c0a287d7095212b435c80190de21d9c0888d391a820e241ab42e58c320b921d6c4090c264a14172d28318f503f601184090c260b941d680fd18b62cb4318928319450eb659c8c650c6213fa172cc7d16ae18c49418cea81fb184c204802301fa2c4c61086312506314207ec02308122a3c2428b1f01fa31ec3198b8c81fb184c941402388120b942178539004618dc58184331629008e1728539085e008c2098417081218141ff85fd0862182c58a8b0509120eb4591861d24ce08843f987ed164e1e14880917501fa2c921d6c57f099a2c9c2ce83e910061eac1d684ef0cd519664ea831915e9182e2fe83ff0812105c01182e5085e14e4218848706aa187432c87e30c162c6c2668b188cb30ffc90987ed082e17f443d8b09099a2c342b985910d0a46ec0a0878915e20c644e9858902be134c05c81b10815182e1ff82e50a72121c1aa861d0bfa102420b8023085e10c430982c70fc6460c5ed85950b321a4c3c1831f0c162cf407e8b3a8c171334535922b15f61a445744431963a2ca45878431058e1f8c30e8595050a2cfc0528b46844308842ce4539885e0b94011841708120ffc1438b1716422c1c96482c70c3a164459784cd166513fe9418286894316541634433890e2a3a218c48724ba28b45478c1c885f184c89f440da996264a172c3ff081217f4309802305ca10bc2068c4f25062c42217c489090e3162206c5fd07fe102401182e5081a10bc9068799100a1ebc218872f0b3a2e2a218c885177510be62c895712b6327431b857507d216448e38803100a1eac36185b7075a128c24f80e103f60e4409c91d0881b17f41ff840900460b9420687992ab632843578b2b08261814311440d8826102430285fd100a10bc31b9257081910be402917518f210bc638440da2ea104c30285fd081a328464b842f8a2e1ad2206c6370d260c7c34791750c260ffc2fe87c70f2a1e1420686af0cca468491581090d222ed2206c6370d260c7c34785990c262b5c9158c130d222efa172c28718c6321461b863711260eac38987950f321e14402924522ea164465a8cbb01fb1abc33240a58a265452011c02307fe184c20480fd112618b420984170a72200c40087ff100a1ed43c2879d232a1b0c38984570942127c217843108660f940718363070204ac17280a50f9e483448d840d0f1613fc9148658881b531427b88490cb1029622b85fd185a2f9c64e80a522d213bc2799515191d02962cf895d081a183c30585fd0c36323c595858509a606cc3e9882b081602941ee48938912122c64242e58c5a1c4c22b84a1093e10bc21880e305c91dee09581808e2732149068c368a7318b429c8c8509162be43498599063e2b0c9158bf90a8303fc5d145398c5a122434786930b320c7c29c8ab924562fb229cc62d09121a3c2a2917508ae484c23c879f0f2a128424f878501c6431421882e5870204ac0c087090e161da43768367264e0d1c7bb40fd98b2307c631955b0f3220143d78897063e1664555922b17c203fc5c54023a3be10243098893115e186420984170c260ffc2fe802301fa308c29c8aaf24be0b9229cc68d171d03f630c862d01f9008e30c88010ffe1e743f79267243255046118c251852008c8b442e58c3218b4209841707fe0b9407ec48901fa1a3c3f692ec85cb2f9408cc0ff171d03f63bd86190c5a115c24484330862496c217868f0d26128424f85390a8204ac1c080e30cfe1c4c3f982e501fa1e74970811922d2195c7bb86fd03fa3872457ca2717ae03fc5bf48938c3214ac204862d07fe0d549358613144e2e0407f889291571214651419f8432067a17ec0fb02560bf48e98180914f4c04191832714b906ae10b81aa9143306416481de913b03dc9e848978c5a121c34748918a8a1504a8e46fb890e1ebc34986950f324b2a0eac58928d100460f686fb0dca030c007801103a9223607d84270235222606994c3261d2216193832315a60c4c607487f864a4b6a183c5f3060d1ebe243880525aa21fc3fb86930d2a1ebc2f085390cfe2efa43fc487100a36843fb88851112223434986950bc214e433f887f177522362438805259d222624388050f5d199632183390a2e0d8c3328453085d221624388050f5e121c4028695100a1fdc2438539110a4b1c3494885890e20142a58bb490ff47745c54877865e0cfa438c6391769152e2ca854a90df04ec9f7485f83fe531a42ed3ff0179216e10e80b902a2455242bc3a307f9213e33b8a9c90930b8c49048438a3e17521ddc039007e0eea41fc0ed057d0eee1f483ba907b04b4170875f279a44da29dc0e11241006e00d853a906f006c5dc48338036312221cc01b087120c600d896c905b006c50c482b803628e2414c01b29cd209e00d954286ef)) (q (ReplayFast.packedGroup 6 0x306209ac13502523e6a4bdc999018125de09581391e3125be1c883851ef9029e76480911cdd010e02180a70b6225bc7af90130262044c376870b240206024b7c0430b5e25bc4bb901b1eca262c75249778b5e25bc0218977014e0a4c4bd825982be0cf44be93f701d6058c4c3898b1dba09647ca498b82624d0460349879d0e39dc4c0c131283525f619e913f0c0e18a4335831492f725bc0af897703f60a4c795833d12de39a401c81631e26012c095897b0832197c7ae497b9e2604ac0258f6107224742211c04f084525de07080dd1d0d25c63358cf712c2196c4b1496f8c5210bc4b549619ce63a241c585dc910b03ac46e483d82020492021c0a703f60a4c02186f38266044c379874705f219342d7883c808744fc3098961014e16c414985af12de010c06889711109010e89f861312de010c0af4971a7ee0ff41cd929092df18a44b58f3480870a4c0fd815d1e6a0cf47968e6309a2058c11b8f0f009604b44b68f3708324fdc79880eb0716010c75d496d87224f024b0c0a7236a03840fd82930b5e0d0c09b833303021ac4386864d256125663149431227e181c4b1895a8e8b0ccc19e453ba3da001c05842d9826e26249e540a7814e40647b180e1054304c40c5d4170225029e0fc80a712c204b40c582a112b24c9c17186ed1ffe1c2c16c42a19e963cec79182e30a75062e0fc815d0316256499382e30dda3ffc74d870b180d062e096804b03f216bc7a58f3b1ed6062c73782e301c208dc01c913727de1d141be83ef0e6e3e1415083fd01d63b220c5c1f91e963cec171818a92c316bc4b0496ba43a48bc1d0841e92cf0b7c4ac496183f244fc3039431052618a419e834312c204cc08986f30e8e0be4326831492c33c6c4b089638cd611c4233812492c30a4c41e495b862a0cf241ec33d06860c5619986b08507058c19e40a783f20b4c14985af24e6029c0968283264e1bcc3a382f90c9a1392141c12d04b63cec070831502ba20f4791828313363b2218acf6b04b607e473782370629029e89f82d324e607e4a1880a70266044c379874705f2193414985af09cb0cf41a183310d61029e939825b229a181c89684e500aa184c308860d1e3623bc948834909c60b2c26580a727fe07e47b58e6f1d9208dc4ce483d9ee23c8c07d883c92b304cc66649579e7617747cf46718b12187c56544418ce20ac4220414d82620532382c7130e09254e239842127cd253e1cb843d128b04f423949418b9e198c358493f86460c9453b493ba3ea507a49ac247295d24ce02680491db124b6027804d1fed24a6494892d03f607b4838492d9252419c0f8908e925307bc0fe81f920d924960f881fd1fe124767ff81ef2031246e0c99148922f3a0c0f78e8692270e1c048932a92234cbc2ef406d80920e040364909827a20c2483c1fd29a5240e2fb8605083d111e0b2844684f309e447fc20103bd23f65798b1f064a298247ac12905c2491c03f48eda51e00d2474c64b08990046130801091cf25bc05848e582661b3a470c38700f123761cd83fc860b0c64107858112d60c12194c20f06511a9688d910105860c8c35248db8b0228da403c20f0632201a46bd299235d234e2048465083d1b4633b83e9075616dc3e591950da2441a41bc051106d233e1cd9334837b06540de48cb826a04e409d8f2a8ee300ec99046df899251649fd436780964ccc06080010d790d1e09c9204816b0dfc1a380b506ce1dc436f427b832609ec1cf84c922825024aa747cfa4e6080c4504081810e020227fc5ad0f9d11fe23f84fe8337066c0f148c1826604dc78748bb85862bba45bd451083d22d656f82c315e122ce190832516f913fe27f8a04915f2f8c2428bee912703a40464885910a39b406e8f52910b037c0728e66903b0b844c747e38fc639b40718e628fc7037c06d8f348f9f033c918478ba21e36823c4c20f2a891e0e2ab855100a2015c1f1472fa7d2138c2d347138e26121c2448b148e272c842458b168e0b2ce45968485163d157e2af823304723a822afc55f1d2d1ad687e90f68d472bec1918ae88d3f08e4332c4bb03cd182e042808b057d17f606784408b73126c24c90f489ff270c19389e488ff11fc27f45398a722fec5d28321158914e629c8a8b064e2d7a29cc325064629e227fc9f90642273223fc3250646270222ac3ab28ed10ce1f49120865b1ebc3cc955a83cf290c0f3831f06590a0616481be83cf27bc14089ff03ce29141918a43065b283451881e7148a1d4451242819462289452189ef0502050494a89d88503079c5228639260e0c9c4ec903d1391079e51883330502079c3568a430d56290430c95090fe61e743c28a3f08ae45a401284ef147a22f41b190c514490a06a118a1c83cf12544f781e722a229020f3c69f147a079c196828113fd079e326921b13921a7c51e81d3147e14b427b908903ce45040cd8c1913b10a0621986ab0d5a28c45218a41147e4adc30c862f0b1e13dcaa082810fea1fcc50e87b50f3a192420493848867486c4e4833309aa46cc35189ef147e14b4520832109ee438a218c3510159105e167815906210eb62cb94f6858b15d41f485b882230d6c237841e81fb022493f40a5a282029489640238c8e176a00cc023003210bc59c4019875a044400c80fd0046184c1ff82c5185e2df45ea848505862c4c9418c510c32) (ReplayFast.packedGroup 6 0x10640ae89b106860cc453b89592af249cc49482a11eb23d44788838f007e50f2003c5af2792001a047c0df01c63a3a009c9ad050d001e20c84130b5e44fc003801301d20b4c6418a3f067e09f40b3809f057e02e40af4013800e44fc164860705a628fc20c954d067e029c0af8a2502c6023c09380c713aa004c7368f5f1e2e3d248a281ef05c64702009c16313aa0e941698a3f0b5e05ac0c087090e1647d43b0834f002612e40df82b70a6e0e944a5882c80270e1c1ac850d076e004c0608e56869f39ac7628345812250ba063d54d067e058c0638126851f14dc29a84c71049049e51284d11266049c7878f351e563cc4793812d05c60e1c0f793ee824f13ac08986f1051e049c7fc8f991b66404a147cf97202236cc7fa41278eca1b6c1c3944515e6245a047c33f02c62894aa6808f018e39c44ea954d1f0e3d947c68f7b1e9a07bc53040c7944a0a82047ca2509a23cf427581130dda023a053c5af048e03b443b82be80ff038c4e44007a27e0b24303860d05a6320c51f8419082618a42d7833b00fe057c00380a3019e027e02882cb01d2183415f82490482021641193f3069d001e2d78629147e320c169913f0c1a181c164833b00fe057ca188419000e0adc1578085255a027c2a8896302ca1a9c3584085810a198c8ac8941051e482ca3c409f856e06fc25c82af03be289404f8a4113aa2abc0c087090e1647d43b0941f1d8e2b04762409f944a00ec27581130dda0a84047d02f12660bf436440078b5e18a451f8c8305a644fc306860705920cec03f8a2502be10640478007074a198c8ac89410a6e168c1bb8ba10972155426380a9024e0afc165825b068a027c05381810e121c2c8fa8761018e3b1c2868ec4818f4c3c4ff850d1cd5029e79a8e631e62244c75d409f944a044c15086eb0de247d43b2809f1dc61434770409f93b24c3c2868e88811f014c09e883d08ca0232003c5af0c5228fc64182d3227e183430382c9067601fc5128419018e023c1be846f0d62493c04f8a41155e275401c914511121c2c12d91ed057e08ac2aa80b1000e029c28291d0813f289404f84eb826604c40948f94818f16bc3148a3f19060b4c89f860d0c0e0b2419d807f144a106409384710d62031c5208aaf228a2224385870f04b647b404081df04561554a5c80b1000e029c04885051d8e511476240c7824e289404fc0c70542012408986ed007640bc364809f03be0bf6492891c813f096c506408f944a16bc0478a41155e27540c088890e16096c8f682bf045602c40488ec727a63b12047c831144a16bc15088c1205a2794506825b057e08ac47389711472254c739407f883205741238c5d126a4c1407682bf011e028404f807f074a198c8ac8941098e541a03fc25b255a1544148912d09d620c4484812700fe280440e8eb91d763adc76082fd1d8520764bd8f1f1e563c3c40e8f2e9403044c37591f50186031e15089e480ff01fc0638ebb01c63b1a063c0d501b23cd203fc1130dd647d437b80c700fe038c500407f9dbe3b3403f8edc94873a141508e668a1b0e1c1ab45058a1a141427d8cc691cf3cd474589e511ce3e62449c051112525c68178a41118225c437886db27a640c47cb8a4320212bce1db913928492b061c383b706b12a767a98f591cce3d3c54e8f509573015404649ef946e401c802902f20063ca482189ef1d0929de803900520063ca48218fd91db604cca3f83170de127be0998078911322244f78ec69113222475f8ec514ee3b22444c88907d21b8a557c9d51cd239ac7308e6f03fa00fc552c38b28152306993811311823e524b8ce8d1d0e07f44b84a0d93b2283499385dd14723a340fe8e86953b04dc53bc1fd14c30e2c03c4a419e6a40bc7958f0f1cc63cec798812d148129160da82d285eb0b8c17a4a159de63bdc50a8ece948707f42ee4a4183fa01e210dcf551e423c447ac8f570722086a51fc20505a528f6993811302663ec251cc93b0dd528de51b80db01c63a7a51bce8501be401a518c7d3223d26a64d48edb01a63a12512ca251462037c06c8e5894633a2c0698ee2944b036c07180d51cb9287684c8423212d2866803900d1f2628561c785dc941b012401d8e731f3e3e549878133120e1b92500cef91da601fc78049ff9cda27be04889b293cb00ec76e8ee31d9a3ba4099804b264e07f41c7927493b33a2c7cc930f26524c9a4eac13702563c4a073c05101ce02324e4c0d51e0d26c697c92f51de526b627b8ca69353036c06a8e5a934b4634a2b47278ae61864393404380860a4c1a1499d8c0e44fa4cdc5a90151209633d85a3015220924adc3e928ad1476099934f05f1010e02182930b5e1474331895a8a3b16bc02182d3227e184c103829325220e7c99184c909c614c419e832f0b4a1472141c15f050604fa4cac0d71dc50dde29a8ba101190cc689f943105a6183430882c9040e26541d286630d6214dc29a833d0662168c0dd84c728f221749ff8377051d26660138818932b0b4c89f86130c1a081c1649431252213241cf93fb0dbe14c40138245049a2062218c629252210c430a498f870243c21c9c0570726023232fce6d1e2e3dd401c804b0256197a4c5cf8513163ab20c9c0550325199611a8664930f035c06e8e5892fb53cc384411d81ee0472302c6051bae0062473c09111cd064e16580350326))))) (q (q (q (ReplayFast.packedGroup 6 0x64c089804b1e29018e2d784eb086e0e5c1ea8063062e4fc493884d3121a0eda031d46d00c62904809809b024d13ae2d784eb074a456418b84ed24e2134c02c864689d751b403188bd148210c409344d182d2289225ec48f0edd09fe275827f1e1d0c5e1d28537249a021c1cb421b8a0229220dac28f0435064e282844d0d99009e25e83ed0d5616bc19986270a5a106419e856f0a060c540c981b501c6060438586ed0226009c7bc88e11cdd06d60da8f850bea3ab20d3c315144a0604385870f0dda044c0138f85062e3de20c9c315067a13e42d786270a5a004c282844d09a208ac1539127001a06d40c981a6801b038c24d800d23a1134619e85af09a205f2281c063204a404c7cc87551e6913e601d803d00723992272c4f10a022eca268c475019e0eda265d4230edd093e056824f19fa37746f4869f1b5112f62d786ab06661064249c6270c4a51b426993390aa249ea1cbc397242111f67e792e11f0911861c0850e889b140c28584f9198d111e18a91d103024d0401342e185c242947e082e320ed0b861708fb505be3eaa170c2e105ce41ba1f6c49502ba0fb2218c5af0a5a026c282901887db0fb43a2442f812a25ea1f7c10b0f910fb619d8178876f182c0408472873f2fdc38586ed264e50047c742dda72a064416e4317862e3b221bac3df06b30f6c1d8837a869f038c0c1870d0e1e1b34230850e814f012c053433181c226c2150c2a113610c5609889d4854303944ca428f83f607cc0fc825920a90a0e8a291f7283d09fe0968f2a8437096410d4267896e185212cc1e91e1624a210dc1f503fa41420dacfb51ebe42bc853905308fa3a8a0d3c1370369064e0fa81931e2e1f8c7ba8f4900960e2c97781a6836b3e8c7a08e9520ba418402580f701b60e2c0fe86ce832707d4a4086f10e3606b463584bb20fd049e81785dd1f31029e027804d1f51018e031809f813640640fb8fe680c70f94817811100c6027c053411187ca40bc4ab8a4109d625842ee80791f2d029e7408fe901be01e204fc0df07e20fb47468e89097630c204dc1f503fa3faa036d30b040a5414a13404380aa08040464027804e3d8c0fb8f3e804f07d40fe8f42800f16bc3148043000e01b4013809b024e427c7ad909b201e038c04f409b804e014403680070b5e064c00c86b125224a0c053943105a6183430382c9299a026c982824d048a06d42648111103214c2093c0eb11ba0f3c302841e822318a42188111059503ce94186070c45009e3148007024e16bc013806d245e03cc19e816302bd03ce2d7802700da001c02188dd01a248bc07982a11cce3af44bb809112f5009e0038027026b18a4093c42f083d03ce7428f29026a049a013c04300da001c01389b1213e403c84d8f5b013f1274973402780da001c2d7809f01e6064c358913f05a653349fd8207004e0a0c35f419380da1d12093cf291db628e4089409f808601b400385af02ba027c3588331299a44fa04fc6ab13620cc4169833d09ca2564939869d013e0a847aa8f53093a086a063c5b90d69028e223844c80db001c31485af190628fc89f82d30c0e184c1649291119e031c0af80a3144a01b43349323024e39c479e8039010610547c68f8b010a3d92093d54d0542096449982fd207e094a036c5af000e44fc16982c90c264a44a18860d067601b488182490482049c1cf93fb133246b2093c6070b5e5334a7486b080db001c51f913f2862184c94885af19060b4c16480c702be028c093860d119e0cec0368083144a06fc36f835d0996533435882670326453413f8f6303de3d2a0c9c0a903260604386874304fe3dc47b193cb1e9509fe0fe81f11e8d099e16982c9147e06fc26586df0b5e233c30694311906099c15f807113360b2a133c6070c1a096c2d592a30152124c1658193280a0604023870d0e1e09fc366826712de262a13fc039000226cc72b42678d9a11844b78f7e80db28942688f351e5e3aec79b8f2b0092232c0428f3b073e09ec26491ad1e4e138c26a81ef04ce01b479940a380a2028c165816106b604fc44941278b5e001c6418a3f227e0b4c16486132522031c4678a25024e08ac88182a709c649cc1508a25206a24b412c811304a61bc448b86db0162024476c81ef1db9096646581332029049e2d78007190628fc89f82d30592184c94880c7119e28940df86df06ba533435882a102be181c51f85af207e049c15f807102a20b2a093ca2504b64a8c0b28a0d13c9031e30680ed048e317415f86df0996533442e827f0b560306358833e810b07f44b64083919612f2003c5af010a0e841fe80830c52104c4b5815f000e320c89f943105a60d0c16480c10cc614d427286b1051e0dd4a3c40c1808616bc3148413010a25ac00383a107fa03440af833d02c6290c01c82d3083255e4939892901823d647948f511e22275455240c18b5e18a4209808512d60e841fe80d1000e0d0c12c82d32af249cc49486f2813f3ca47f7900d03e22862042c085013e001c053c15f02ce0cf2042c09f0832104c982809b00a2320c89f82d305960934122860d00a2021204fc0070086027c7798f53211604cc08986ed0e164d64803409f8b5e001c1a1833d013e198c18a409f808616bc003809f146e0cf40af816314860b4c20c89ef2af22a749398a3d09d64b9c49486f107de114450a409f85a6) (q (ReplayFast.packedGroup 6 0xc263129514860f0c1c18447c18b4a5292334c6070cd117f606785fd2a651d962d082b10eb71abca0e472789ee1c9a313c35d0c4d1d1627788d68c3f190c30f936c8c8f21fc88c86468e7311c423788128023035c00843c5878a193a37ec539217d1bce01d927528fd1b7e17080d31dd51b3e2e988dc818f1b7c06386ce8dbf031c82245218a46148404646db8ae64aa236bc0f10ba2215a367d047092e41022e5c935048e00aca3845c18b82172a364c0ed016a217235ac6af068506c62c481b087470e8c90e46a7867a172419f434185721abc1a04367966e2bdc18c89d68277091c0ea412f825e04ea001d33306ce1af4372800325e51a6e00091d0827704ec7ca46058c0a402477290151f3600447fd4699826e04ac7db467b81aa36222e5c5cb057203ba26fc4df115d197e9ca81bd28f9087e10f85ad051919262718a0b2209191e192915c8c83294c18c8c108c4f1564a4d4623870a43aa309d3330e11181630280e101aa3bd2302d00901ae3b922fac0d512f5021609d80848bbb04b47cd419da4b208a40ce8c18898f160426345b98ada4ffc92c45b58b9a17441a145ab97a6313c07f8b7a8b47186496143058e961fbc1824567a99a30622aec5bd0ab9086610c8034885f0354217455d8b8e03be077885c8aaf487c3cc87ae8aa3137c5fd45298a522fe2285c5bd0a15150639c8a4a8a7b2b6c8f88c168a6b2f1c07f8b6e8a6332bc5f880ff173914a62a08cc28a4f2a8c4598bd48a1f2b642cb8ce0846b08d44e9450d865605e2285c5c70ad9135e7e58fd709ae3eba185c581061514161d283a10bb10c2e107830a8a074c141f1c59f07c514066508bed194913b6056838b06fe38e2275c0fb24491386028805707b5134e33a8635247a45d2268c5a101924ae2265d2130f3d131e2bc81e689832fa41918b94897f303c1918bba897b035449044a58ae6462c26e44938ae6514c26e447d81fe29e2230c095016503ae07593f688a3126c0c143658dae0d9437e444d81f64e82223c0d5030502ce07180b2834718bc0d142df82b20b7a041c131010510fe45d8b00886f04e4446443183d64c4a088c11117790476094811c883b081c36f41b78a4e06da20dc0511065103e1d8840e8827124429e43e78c360f9a1f9c58f0a510fc6325882887df19f441043ed8c96209a12cc55d0ace0f8a0c9c25903250f7624883da876f1c245fb439781c6451a1a7c7c1069e30541908bc0869f1f0456c433198aa31fc6608cae803f46048c3801e85a35034168819d04a1075610281c4836f06dc0ea41c5849a071218bc0f91f2106c60d884d2801b003424a833325690c560fa81ef20950b6616c89a885fb04c409b8f6485df0b2c60c42e181aa036c72f42df82b60b3401a42dda0363e84171900083bf06640ef42d981c2261a150c12b026e3ee2147c33105410a0603b807308e509fe3208f3c802304b400840bd813a02f20cdd12d03363062126c24d227d099e9c8841711d9093614082d283ef184430783ee836b0b2c89f41a7a27e0b4c308806280230b8c0084195827a20f20c9c1b5051e41340fb908e8117022c99b418ba072362c4728d2c824f08244494111a62e34ea06fc137229502de2a9856504ad02d6121824b0ad9029e2a9856504a9026e18a827e810f02b466e8d151b32365c05a8cf680db1f4c1ee4063849a5122009c13123a1003624a8333001a001c00986ab284604f4a15847301160e74a359429284d004e19980870d5616bc3138013092614b2009c6ab0b5e132c355808728da288c006894f0c4e04f422980072502508c1ed843f08e600bc07a808b019e078c05b8013215e43648308f85210607d416f93508027004c03680630136164c3fa87f70f561b0c2db84a501c2029a05bd46d000e02dc06f80e31b0a3d8c7a582d91ee1037e2188f3b1ffe40ac4b39018816f004c1f48b090a022c3a053cd851ede3d7c16c8f48813755049338619167d021e1999423001a1aac1ce894480f315cc2bb82ee80db2fcca548cc880c7299c2808a6c804f013c02680491ddd00362d780070cf61aac1f68027001a1a7434c84190836104c0af833d261608140368615020e4c941d284c70a6a065c9298ba104822062006c3330c4e106401383ed0d5619ec0439423067a106c2d7800701360b740d0829326160814a1381c5032a08ac153824914461dbc0be93f300c6037c18a800d00ca14140c0870b23da01e4170847c80f301e424d83e9016e3ac203cc28707e601e42c985b50f9a1d6c2608b2e80f32af45588ac2801b0c54053807923a200343f180db05c24b8473c40df85fa037c80990251e6a23d47cc40df82220fc406f80131d190036230800d069d021e2d786ab0832009c19986270136001c043409b874a472a043c5af0c4e189456585510aae1a9c324876f169a11cc0439427006612fa03cc03b007e00e4735405fa84e4c941334027804e1aac2d784bd00bd018e226846121da0dfc873405f804e1a6c34c869d07da1aac2d7841b08320cf402f83a522b20c5c93884d30ab2018c21b84e1296e0eda031c4190836134c2ab92710b5e13b402c83dc80bf057c20d8419067a134403184f928da026c1ea805f062a062c5578181034e1c3c32f838f00f21144762409b917a05a427c809b00bf017c035844681370c5427c8181034e1c2c38686ed083a) (ReplayFast.packedGroup 6 0x16bc67c8d2f054a04c4399853b2739002611b8dbb1a8a343c0f9800902621b743b8405f814e021c05683510c06183c3088609096217ec89f80ab0386017c0ae80b90f9207dc2538123011502ae0568351014e17ec308913f032602dc30185630aca154c1288235013205740688c45067a02ac18f84a701be1b2c281838b17620e7c6a240d18aca154c1288611227e021c056835127b2326c6f48e151b760b541198810814f029c05b808709ea062c30884b7096215942a9825525fa30640af8087096614b42d780ad007e180c0688917188a0cf407580ab063e36746f38e3f0abe037c49683872739062e04384b10966062c1038533074a129a0c5c5650aa6094405b8087014e13d40c540a7816e156c30785530bf607040f885d704e6070c4b580a683e3021c25884b30b6a14b20e0c55b0aa6176c0a5c0870a823944722849b1b4502de0e080b7197e0f242768883010e320c463814b0ba6326c6cf8dfb1b7602640fa86ca8297070405b8cbf096e12cc19f87d103e2231c1e484ed110605c40a540b78382086c04380ad06a214fc46383d9016e0264253931711060cd40f886ca87b3231c6418087015a0d4429f815d094e4c5c44182d519364584158917f0f7a052c09e843b024a00a4a57414b82961b2c1ec42d59b3e37ec6dd8d451af6026449681f50de509ce72a8087015a0d4430884b1096636f460c93ba8437021c93b84a682ab021c25884b303ce055410d8a46846b15942a98251015a0d44258869e83ff04cc37941c1894e021c0ff8505046a070c05380b90381070e30884b1096e44fc0e14235894e021c0ff8505046a09cc00dc01b02bd09ce98b939f029613b40ae8913122e1b2c6968d630de6362a0ffc343010e07fa11ac4a7262e021c056803f096212cc1d2852d197214140f4808b0296244c9cf842106860b544a986bd04a61da469f94471a7907fe2ee86b083174c145de4111863209ca068c611227e4d9405683511bba36bc6818e0b0469021e25380d1031615bc068861103fe3064920822b096212dc62e84a70316198c088805503e2015c276804700a6014404380ad007e052c48991d083ff0344253818b0cc6044402a81f100ae014c489930b03fe0f6627681f11226362c2188d8083ff015c27680ad007e011c029814b23a107c60ff81fd03e2370a0ffcdfb03de374a088c18b01a2129c2b784a7015a0d44068855b0ac612cc25a93e908de11c45e6880f02220f64982893302bd062e06886030bf6199c65f91e7031507060ae81f68317129c23880d10c0617ec33384a7074a1fa460640eb8c06183c2418705149e006a06fc4b109662264443928d1115034625383430c2244fc0c583a1096212dc06881c3014e1abc90e40d1815a0d4425383430cc617ec308913f032612cc25a93e9179a062c35784a70cc613b41d0864d015a00fc9fb80eb243a03443a380b701be24b41298d348317129c1a18663015a0d449dc891d007e184425884b3096e12d42fd913f03264fa45e6841b0386070485c81ff0456029c6cd80b9006a03d40c58a09125a34cc6a293df1a7d1b2e056803f1281106e0568351094e0d0c33185fb0c2244fc0c993b90aa62474326856509620944088930502be02dc127841b125a4e7c12986cb1a8a16c469f4237846608dc67c4953815a0dfc1c38e3292834744496c131125924ce0b48110925b04dc69a48838e8e220c6cd469f9b024c0c91a81e6816f02dc05684b10d3d199605684b11a0636bc3328e14924b02646c380dd19ed247604c8d9901ca361a48bc917221207cc6d54747809e012469146cb815a00fc365874705f237648af91788d3f36046c78cf70d3e367a28dd1e90a3647f248bd1091bb116e603b807107f90dc603185b883c702341b881e28a0b156c2a985048e4b01dc03a8cb88863360c6a5814b015a00fc9cf86cb0e4a337421849139226362c0968d4a922704ac09b8d4e921b0eac93649098b76331247ac12d026e3e82476c6290c0e4d5a282c43b0a09239e53f8a7508ae29e2282c5051289077e10181de8bbb1a7419e45ab8b56314a133c38f071a263a097c12f0d32177480a415b84ce056c01a48dd83e2108a465c03b007e3dea36fc2e10dbe3a3a137c59904dd22363228467111922f6234813e905313bc0e745f995b620a454a441f894e107c2fc93fe902f407c46e88bc85bf0b7c40b40119f3a402c80b8ffd00223b9a041c0831196239a097c139025d239e80a8133026e3cda236c1f103f641a21f7c3ef212111ae236846b0119239602580491da123861438b3915c603fc57b43efa1423eec77e801120e5028e23384090c8a028c0ad83ee91bb126424b901c919f2c9c2428b1a89931324335444f890a0fa42274433891210cc2ce48c185860ba245ed0c7093a40820c3c401090a061a45dc4570049210e33a8599041a466a12ec61b04b919c62c288428a4b14941af8670916712ac2cb884e915f182c8ac488d8c4219aa444c61916a921de2bb8299041a08fa42bca1301fe279a269c4ab09a517b610983250bd9146e8f5853c86df16941b7851b299d20d60be883d02f520ce30c8652904b0c9441248318b1e13dca6284d9038e0d8c1cc482d95da03fc5a94829950203fc56b482781fe27da412c32314f9208660e80ff16d91f6e0dd87da903b0c9c00f47818f0252b23f1c3331069))) (q (q (ReplayFast.packedGroup 6 0x22bc87d4093853208342c98485014e100418c84dd094a1fd43f6872922a646e488d823d10ee4e5c23c840701261b8c0a183af09ca1aec1364025808a11d424a8333256a53842d4801d008212cc0a581cd0c32009422b88e7150e0b0c3a495350221011623a800d092a0ccca74862b0c0e53842d4801d0fc6010402280bf03962a544e58aab15ae19e416184570346444453741a3959a2b5c27b858f0a5a2b1c87d83e70856068a0e5c33329c2072c0e6c00714d1072e24a8333256a16a400e84750396052e0a58a928397163c2b984f70c32009422e845708b621344288731261219fc0e687f523f61eac07285b2817f2a0453d8a7f11ce0092022c475066653a431594e10b52007405f804517662ed44f88b850ae6115c25884ef09ca2e9c4c88ae6808b010423a83330b520074a7085d5092a4ad4022814b800e052a022c475066653a4303804513ee2e2c0e5829b0fcd072e0e58aec853713dc3d582e516f5072e26291111759011627b85930c321cc4aa08045004a01340e587f30536115c22d879d114a21bca6045d582122d6c5b488bb16cd02fe19994e10082175405f810909ee54a40e991710f9a0b943988bd2817f175423a800d092a0ccca708213064205fc2ed86192a821fd43f6915322361f0c0a0817b017e46d4a2745db98e2325c22b848521b905fe16183210426164c8f984f72a52074c0a0865d0f6e045436294ed02fd175619985a9003a001c1ec45c19fe641ec24c9078882b121490b43eb939e0c6457643d996a60a8e1518b28861f0b0c31c864685470fac5aa830f14da0f64151430f850e0c3c1f585c116a90c3e1878afd07d62d541ec833315d60c8424a90e087d72c3c1878afd050e45cc3a8430f96520a1c1ec830f16aa054c96c430f861e2d4c3a88b0e87b30f644ef814b18da2bf21ecc415050a0fac5a98b0f1652160c1d5814b15fa0c4c5758a6d0c720c9c1ec44158b5e1ac40a586c115f90c3e18991768297052c5a94307890e1e5c401868b08f1052e0a5831913be105412d8b29060e2d5414385c106661ab41878475092a53a4a708b1d15d617dc3158b4708020b0c19086e703a62cfc83d885f29391706242847516390c1e0a5831913be2ca42e0956114da0c941838487050d17062cc8415aac229b2183cb290d2a460c587414b82960c1c3568333050a105453684952251105626e87ed2236101c575414b961e2ca41438b55060e0eac2bf814502962c742a68a6c87d71ab45aa430782822ca41438307050a1ab45aa84870f4a1a44575430796520a1c2d784dd0d621fb48dc911b272e0c1c58e831f28450e7e2cb839e8007012c06c8002823b2444087405f9df601540298ed70a82017c08e8eca80bf014c76b805f07d61bc42e043eb80ae3c14783838100aa014c2a088091dae3bc40f7812d082a473c45883eb1145017e02a80531dae015c78284291e12108477880732822193402f87410dda17069938eca823b50dc08e422f83de0b8c11741838e021bdc3c78182884b10941a3456f825610ba2b6c2e30acb04ac97d456381aa510a211c1fd0845118609884608abf18b4889455d893a42ca2adc49b093242aa2a9c6390a91060e384845f00ce060a2a1c263138d150677882e31dad14fe65d84570509134610084d08a771e04a94450b929648ec3f445058cb22caa14fc05323b506e60dc829e808301048d845038cf2271227ac65f272a0814a7c43379606307c27a8c21066e2f145b68503000e0c8460d8a990d5a2612281c337178a0ccc0038c1b0d5a42fca8c8319140d13d65a08bc516da208427a8a07183e4c4418c87fb0ff24b8a27ac4f516050f06a3a86a5078113d60038c1b05721ad2276c6450c42102410341af859206ba268d273114112ee2c08680896f2a4425ac00714b90deea70942306f512ce0038a6e8433087410c44b18c3248e2253cd1119262c2221dc3250b4510c62c285210ba9106e3e991d900690f1610683c487b31a342f1910a835f06bc60c43c790ae27ea1e2c4ab0b2e1b4a1cfc4ab04261c1a004c00912110e1e00488ec86e3002436443358012170205ac009016903be00480ee8653002428542f580120dc216bc0090ab90b56004935680c70024031427b801209ea154c00910b90a0600489a084e7002441540a9801202a2128c0090e29041e0048106849f00249f9423780120f1a11ac0090cb508ce004935482070024081421b801215b2103c0090c2907de2c0857f142d07060e08284837f0d740df415ba722056a0f9c5850bb107c615c83428387187458441c1993e2e5407f8be8832748b4671418ba6fe2e4a0acc5ff0cd1028e0ac80a282ab048445e414b8b3217b2075c3c507b5037e07886ce81a3034c36a40b78552134202fc12d00bd02b609c86988157460c54791c6814f15d43684099a9ea150c44840878b020ca202fc1ef05e9006e31088b68013002403b808700e6129c2398491010e1c9402b805500a6180c30784b10966293c1408ce5127224ac497893109e64f7466e40098036002405b856302ba017c04c9305094e140c5d88176813312c425b8c5d0436184460c80871936367c6a28d7b0132362202fc009057217ec30780b7001225ac04386030ab6052c93c86b0801302b401f85650962154c053805f04aa24940e18235049e199411b81e700120e2c16b81550976) (ReplayFast.packedGroup 6 0xe04028805f01b2015483e80531f8a080c2d7807300e2011c03a807700761a8409493270de21db446e91cf07ee0fd487181eb0ea215fc1a18ab10b4616ec10386711291080e01180ad00a2015c270864f00b621a41328203092a26f2132c05100ae193c4ae867700b621a41d3891f0b3e1384241805f00aa014c7e290db1c4241f486980d904d209941c094951076160c369879908f210041b28f7284070c94101429b895212ac4bc4203839623e2075c20d1165008e02b80510046120c1ed40238046138410180eb066626d4491895f242e12444a140eb815a008c101805100ae03ac28f83331246257c4c686510c3a48544a14203866626f2011c0ad00a20c7c02b820309c2193c1d38023135e4b543ff919512ba25cc3e384911279008e18f805100ae167c011820725aa18643ff87ef05364a8415c881a85371ffc3f79284840f255448c918322ea1a4c315840c8407015c19c831f015a01cc038805100ea01dc075864f0a3e0e9c2b58651040e0a6c3ff91950fde080c8c1926712910a6e8ba86930c6e24c2103c91f121e240448583370c6a16548ba861d0af210043ff925509a653f48ca82c105fe120496988cc8407081c48f41cd8bd6100434981a3a3060cda056c4e1092a0a740e6829b015a080c0d1429d839a0a6c35884e1015a0a740d142a5800e220214ec4830b221944003829d0ffe0ab43478337151e249a14ed1950fde55042f2887b241a220214dc0ad039a138424186ad0d5e26d4143891912aa460c54787510d1e0c7c2cc823d10c5068e02b8051050a25a435589ab07ba254449b863725ae18744bf888f255623ac169925103761984417859506321f92056c1cd09c202b432686b10c32120c24781a32a821fdc361829b120a251c90b892a85372e8414d890f11760cda14dc3e907e6557c49841a3922a254490b8936815b073427080ad03450a4646a88ad289621520d1c23d0d5a0144029817502a6068a11ec05500a2545a0d1c619090601440298175028208f40d188fb0abe235211ec6191246157c48041a380a601440ba81410c32120c2bf92190fda46e488d81a308761f0c46441a390da1e4c42a40ad89c20cbc195833b063e1ab414881cd0c32138424180ad034618b4957857f119a03fc45141a392ea23ec436892308ae084c942857f03461fd4459895e815b014414785af039a1384241805500a60fbc30280ad03021c34387829b11f6232418c86330b3e21043ae823c85371cdc30c805700aa011c31692af153608f42c0857f0cae13bc23682a51016241c50e42918c9a01cc03b849108e508f630c883309622a6c2bf8922839b13840e6823d0522072e19581ca847b25cc326807300e20154029807500ee269c3588ba10d3a0ddc4cb823d09ee420c7e790d905ce2312148c8f90d5a26f407f88c484b3257c46a832510a908ce02a80510b420a420e6c233039908f61f4891e839b07344d342078ca224f41038972846713842418057135e25cc3548339137a265c8ba87ff232a194449e891f040f487c4ae4203800e227a0edc05700aa267c2d2929e839b001c44d41cb82a654f20d1c05700a6267c4a1840911d1041631e83ac808b4b041d291a30406192c2d294cb08120bac09e808d291e1024175813d2582119c32585a529960e948d18203011a0fec41b92bf020a096431283b10766081c1198045006a0b34209417f95162a1c54484151509052e90f8677075608348b24143a60a059c0af412188ae121490f879523721e143cf88df218902fe20484190895029e3ea868281270de42d340458c520b2c1034041a9fe468c1bc836f03b62ae409090bc804b0de4928401d8c7e061a006c041092a16a43f1833308ea0074a7494e10c56003414391e3008a001c59b8af715c62cc42b9828702fe00945324045a3c62fd465d8c811962317c5cf82c30c32100494b87f3243230ca006c495066653842d4801d08ea1f8c020800d0126011405f80a715f62d141428a6b1636233c19081d308ae41ec86e808b03c9029e05f8142812702fc24a87e3001a010457d800d0126029c24a87e308ea052c58d40a78666538405391270679052e19985a9003a12543f1800d050a050c161867929d218aca7086190346052c2558b4483470ccc2d4801d092a1f8c006828508ae0f943d1849f090a2c9a0a5c7d708022c9a0a1c4950fc6003457440bf86662674a7440a7866616a400e84950fc6538423a804115a651cc5dd8c7519b6074c29f876f20f1024e19984950fc611d40678092801b003424a833308ea538402280cf0fc6024e07e8834808b033c8de8359011220d2012c83122e21f340678025295a082c88640258956163c27b88310f6245c488387cd074e456a006c475066653842d4801d008201142bb80250532003408485d50a76001c57e400d804a011419994e10b52007423a800d012631e40538b8a81270a6418c814318de0a745c4400d808a009414c800d092a0ccca7085a9003a1f8c04980bf0632050c0a5829d1929052e19994e1028616a400e8b9682870c6414c85930c321c9c25d87f50fda1eac88d84c3080e2dd205fc4950fc60ccc2d4801d29c200340228025012632845cc80a7804a11d4006833329c21254190817f0bb5024e14c822b090a024c053832121ba425422b912719be074c2e040a7976a2efc22b84f7213a)) (q (ReplayFast.packedGroup 6 0x2a52108ca9700062a2c0ef8a87152a18645168a8883bf2a5454581df152215cc0018619151219fc3f691010d6e003454b41df9516077c8f28a9683bf29740018a89090e18640ef8a8d2206270c95087ed220253ec47841df890e108493387ed220245d408494bf0f9e468a001c4b700061abc5494003896a2a445498a5d06864a0c3038002828f2e74aad8b90817316944324071805a00a405c8070820f041c0af404189220102011c023202a404c24b9016812f025c1098211028d01068d192c12aa6010493981df0176095a10ccad1193e121463b404586f2011210ac38d072243b203bc2bd00ed081e09e808c840716648b141eb86ba00d20c3c631030d078e25485791b21000e001850a83b7000c10c41cd8006106a0e5c0030861056e001815a80db000c03641c98006078a0dac00305bd068e001846a8293000c39c412180061482079c0030369034e00182ee815b000c518408d80061d8a03bc003087101d6001827280e7000c41140718006207a037c0030d7d017e001881880b7000c20840578006204a02ac003101d014e00187e880a3000c3e94035800600d2023c0030119008e2ad855d2159008601090dd093a435a010c4990f89000e010802300b601540698057004618dc05682fb00b6014c001804707ca01cc038805100ea01dc4ae894d0b2a45d43ff88050fde1b0c15289510d5e017c480852f00de128c4a48459085e1d9414840578046034c31b840101e602b402d8023000616e448f920d0f3220143d7887f063e015a079c0d30802008c31b805b00060f94079921308b21dcc3cf84a30046000c029804707ca01442dc86af00be17d421780912a4a151c2ca890e81a7014c0238021004624c449e8927034645d2056c1cb0046014c02388d511f204248ba91831199016e02d81cb11b1016e45880211256008c4a3848b00a6011c4b283230a961ffc8ca920f1209014e011802100b624e4316893d0c3224ac0288053124e121c1aa9113028205d418f81cc80b7008c02d8973050e14ac4a3405b824226bc01184890c6e0084069895506aa18744c182a3000e0a1402d8919094202b2090c4570046122431b800307ca127c03787a10f3e15142cc8591232a44043e3869310aa254418f823c81e7132c24f40218ca2008401181cb01e5015e11e88688043015c02984910892008c0288121039605dca50802111620504197944b10b10486248802300a2014c0e581772942050418f832f0522121c47140f3918a23e407f89ae80df443c34740558912121c49340478b4a015c02a929e8047015c079805126361e0c0068047136a25d4011800300aa16e449185d30b7a17340a4828b133e21b44af85970242250c14f806f08a64cc461a898d08322b2a023c047004503ce01180f3008f1abc023414980ae01542e684e881e700344da848312ea000c1f2805700a626f430c892324321fdc361849f08a6115ca33894281a72554200893880b7015c02a805a8047003401140ad929a243c4cb8931242e264a011c9bd0006248c056898d0c3a008a056c89f008e26f44af80ad0c3226d4266841901e502b6491857f0032000c1f29219015a034c3fa899f09de147c3ba89b528ae18bc96284b081a7000c1f2830912460d444d29218815b015c02a804700b7144c27440478b72000a011c9bd12ea257c4c692670fda46e43f9879d0fea1dd4254880d00a2017c1f2805700aa014c03a80770756515c2a3921f06a6034c4a18651234626d44cf85330c5e13cc32a84d70d8e4224096822e8007016c01181490006138424189a71356072ca9e88eb028225443d286911171000e056802300b60524270848313560154028831f065e218445c85990c721a5c401915300be07ac0018046829302b4028805300be05240e48fa11fa201fc0f091f50e120a840c041c983b60524056805100be015c0e483dd065e21544298859089e212a0e4c07f12fa1dea0a4c1db015a1384028805f00aa07ac001816b200215bc7ef404786860c7c149826b200208540a4400383d602b4028805f00ae015402980472076410416e901b070207bc0968002808f02b4028805f00ae011c03f812b030217d438480012666072417191d121520e0485841eb815a014402f805700aa011c0298fd11f5e3f2c06c83811f423ee415081ef0d3617d20edc0ad067d052609585f480b712542704023815a008c1018149040e07ac0e5805100ae193c02d825903b623ec423859907ba0b1c46841db80a2015c327805b09c2120c11981db136a0f7490b894284670c941918844840f0524011820700ae0144327892300b6212c19281cb1199081e01180ad03d712548d94149815a008c10181eb040e16bc02b805100a6017c7e290db21a603641c083f51ee605243bc42079c621ecc0398077040e249c4aa894708e6115c86f42079c622e8402a82650466081c30c899310c64a1c45f426580ae01442b5864e840f46cc24187b3174208cc02a907d242a22a442981d3126107ae1018673004602b402b805500a207ac3278923074e016c2bf886d03b626d430c921900be388483e88670fe9076e02880570c9e016c436895f124615fc2b583a709c2120c2cf8673067219c40ed829b131a165c30e8651128618ec200920f0f2e1e543dc87d704260b0488b88fa83d7008c0568f73004602b486d805721a6) (ReplayFast.packedGroup 6 0x19b200dc51b0a79002604486af057a0aec15c82b105ee031400d866d02b2147c1b09409005a00cc0048a27045100fe312803e8203186c3fe40b9806602e207cc383042903d6306838681cb01149bf40e180a20ed206fc5411df503162378471008d030e5af831913d901be1f58adc807f0d7c09095148077064c66f4031904e280a002c031219200147df8f6d2046038c4c04031800a3efc7b6812900623f8c811815f01ca10bc77f4031806200147df8f6d01ee04a4811803b283100c60ae8ea9219e00147df8f6d01ee04a401890c3021e0f34375893b1dfd00c681180051f7e3db407b842d27421bdc3848c06800b00fc7b69023000a433409c803100de1b8477f406fa04600c47b6803f08c605847f1403f80de408a002c031000a408c0ca8f6d021a3f8a018d02301ea433c24c90cd093643241d08005027a3db4098841911962514310806f1c32065409282d51fc600c40819401280e434485186f10846430a002c03f2182001486480f5219e408c06f90cd0932038c2108389068d001606f90cd204604e421080f5219e126401f90c10712117c8fc870d000a430c1e684471dfd00fe81180df219a04e407a90cf0932108401f90c9071a117c8fc870d204604e407a8265219d00fe00290c30692138c312902301be433409c80f5219e12641e68eff007e1c24223403f81ea433c81180df219a126477f80d5000a430c222842123ea1dfc97b80c5091a3f8c12d868902c606d437e400581c2432421080df219a0e0c811813901ea433c24c845f0f0e1da439690c10f1a00fc061800481c3108406f90cd0706408c09c80f5219e126422f87870ed20dac26a872d21821e343b68363206e3864071823d07ee07a427d85af21a213b488a40df81be03e2061c0e101b603548498ea901863bfa06fc0df204503e621e90c3084210647b690c10e5a4cfc3b5406f81b601bc75440f582de05947f190231dfe19ec7b6403fa14607d401f905a81cb030c1a140df82623db2061d3051c320122037ce1901c6038406a90c921263bfc98280498486092c11b403fa14638640f781f903fa41d4849827b21a100ee07180d521920f3c77f4013806606fa000c0131c1e00ec0008d511a6e03dc16d86f900023544a1a8d36807700ec0008d51084e10a470883c91c0d00ee01d8e0f0027004c20c8e028077363470480e3093a34dc00094151aa1004e6f78d37002600046a884ad09520d5c2ef92e127ce0e2c70382e30842384c8a18dc480271d9c37a80011aa24c9c69b40018002380c01f84af095a363469b80131c2205bc0b28d1f1ada012406a809501f21acc1db4013802600ec6c68ced093612647048e0f1c2e0e8409e8945046a0492009c03b1b1a000470184ad095612a4210812300de384424c8e0f11de004a037cd370002380c09984a902ca110c6b68e0701f2047201dc06f1ada058468f80011c0600ec70783891b1a04cc13487610e16111a037c0011c0600ec70783891b1a34dc134932f280100ee09e803b107a35b46c68d37024a03d40008e03026601bc70385631a3e0f341cb8e0880df04cc254811c8077000470184ad095612a4210843d0027381c1bf93f48003004c6ed80011c120394099806f007605840b181651b1a347c6ff881704c6530c0f0406f80de00ee6b6803b1a6d01be0008e090026376c256810102c606540b088ef1bfe108468f8e0704c6508437481e0807736340098ddb0002382407280f900760254037403b81f236340098ddb00023824072803b00df347c0b78e110936451a01dc0011c12004c6ed813308c2150c70881711bfd000600084191c1d000601d80011c260e440098ddb03f6363407080df1c0e0f24708849902660f3468f804926f900066c680131bb633b403780011b8a030c703803b01be07e46f7403b807634da06fc04f01c204cc8e7870f17ee34da061c34907964d1c06f400183da0002037c0131bb63634070813319da01ac1c18e0706920f241e593471c22126406f8dc500de030a06fd37303320f0c10d40c3895e12ac0eb825f04c237fc0b68d1e8003038409984af0956000468f816f02da38446ff849904be075c037c7230311000602684af095609840eb871f0e421af437280010185004e00980df1c2d004e0378013084236347048e0f093a0e340718e0f1b1a04cc90240138026347c0248d3700763634704806f1c1e12741c680e31bde04cc901813319da51943668e1303ea07bc6d6827b1b89004e69b8d8d1c1201bc707849d071a038c6f7816d1bfe004c092808904e6381c1a4837b02b6033c29c4013807600bc13c8dc5009a07bc009406f9b1a37bc7048133095e12b409e839d0352384c104812700de347c07680491a0200e40488259024a03d41178d3684b312b4210843d1c0e0d143749420835304f40718133095e12b40fe838f035236b41028047112603b468f8d01009200e49a4809104b21acc07a8124835307f401e8259032a35b469b834d035109ce7078e09093a038c0b784251c2106a625784a9035109a625684a906ad0996071845084b310f4703804f026609641c2933a84b312b42558421087a381c1c28368826737bc0998d368407080c39a951e84af1fd490c423d81c60012119c41702b508be35c93b283e70a6440e4157844e055c8d541df8a3e07ca0bfc0070509000e00181df02fe)))) (q (q (q (ReplayFast.packedGroup 6 0xcec7f681f504563e8400a82dd2a9a06340d2871b0de2227479e4015812a0cec7d0812d1fda07d411582f30e7e1d0437b8717034a00543af41159dda318474c410d826e04340fa82f30e7e1d0437b8717034a00549a8875f1e3904367d392e11e8902d617192470ad9012674c804920c5025619d901b012a059c0b18efb0542061c7dc40958676406c7f080b51f7205b477d809505fa17d205ac33b1fc2406c09580b502e610bc77d40b58676406c09581151fc20434197832b030a3a946fe90b702ee060c11487090dee1134210842d21520f341eb83d3216202d424d8073011620fa114c33b030a3a946fe901b04ca42c419a93c8830742dc80d812b216a10dc24c84270305061e06a81810e161bb49938f64830b0cec0578187030a057a0c3c33b20360bf4141410d8676406c19780050012043475280db030e0bf40c04187a0363a9406d87090e1647d48f68187045608e4040860b20ae0814449941f1df5061e9de80b11fc202440c2c1671df5043619d901b030e3d940c2870b0dda04349938fe102c63ee20efc2050451061e19d901b053642c4071818702ba05cc0b88fe11df6077c7dc429b81da00249fb833b040619b2148c56b0ac215641b8428d8b5e1ac2133cd710c9d0966a6c8174843b054c19591ab0ad619f419f833d04e6057a0f3c4c70cfd061e85b849b203503362cf80cd04b1021630c8b1f030e2cb2018c03114a9013680d9045010a412201cd087009a42dc82390871d6604dc0f780390639072e59b870516662ce459080ab160d018e03182d6800300042814133a11a3d5c7d9906b0266369a0d8c319061500d60d88034836b16945a441b387f230fa03bc9d313c6056c4df807703cd02a68ea80ff00dd01f6143819b0a5206d45af88db174901ce15d82b10b3e003403e833f0d4e173c0398b3714ca2bdc59c88db13ad01ce169913f049a50c40d9860d00e6004c17a80a902bd01f61338009001a0a1c0cd8009001a06d414385290b020cec18f82bd0b3e0a4c10e933d039602240aa814306ea120c0b585a302be2fec5d280af00f9099e15e8009001a17442e983f9050e011c9c68529036a055410e8309083204fca8181710632154487f421d849a23820efc77b03be1c220ddc5a51371034e2aa81bb22fa0d7410e80d284c71c0c90c41f18bde17ac8cd417f801a31ec0bf81f117be2e2435283d90fda098a117c20f0b02213c3a787f50752179c3a4417f83e22f7c63c831902fe0f620f8cb4107b105fe0bf8a1f03e231e450f822f04ce31a43568c7b24ce1fb48808b89235e0a32117ca1f18f208bc3568c7b22062e24634861d066e1a34146d561155108be50f82b9045d099e2da899084c731e41318c692206287c18c92e284c7499c63c40f984ce098c07c90f28517115c7e9414b8b06052a12fc4f105ca462429741ed96b207b40038af083db2f1c12f8337001a2f545e981ed1796187496b425f85162f440f68bcb001a2f545e98491178e2f2430e863906aa1efc1ff825e85172f3c0068bd5051646bc10880090d5e0cbc06785fd0a2e1102145c1ed17962f4c3ff87ef24cd09ee004875a83db07b45784279890e0a220f6c27917a209ec28f81ec84f709e45e88007179e16142cf86af0012175a13ccaf103da00345ea827909de144c291810911ae0844158828a84f32f4c13c89fb0b0200345ea8619179209ec0848595178e49a444b428b865e13fa13dcbc917a618640068bd525820cdc5168bc684f32bc44c8827b001a2f545e9861904f20424289945b179d09ee0068bd5064e55841084279aa7226443a28002844f0894a5591ab0622158411382cf07e109ce2df85c906e109a67968f69093a3d9a131c38f0722188a0efc0e3265906e62df85c90151056e4f680c5801a27ac4fc8487018a27a420489f7092203944f891752306279a062c9f913ee12244f580c504c627ca062c4890c6e27dc29592d70802484c4fa861d0ee6167c0f389cf099a06e428f835113ce0b1ca2b85990b2a0f944e089f103be0acc6f680c502b5098e05589e684c3033c1ee425f81ca042212eca8311662eda12dc4a904b9013e2c180ea8097013c025843484b312440e6423d827a0b52087c635021d08d62558595109d06262ba8188845f167ca49407d863201f201ac40f006908a6123883e84474824674421b9452440c6454215848e081419a883e840717441d14131826221ac9e741ed800e2f3a0f4c0ff028d02662f785f1013107860038b1283af487c242872a836b06d451d41bf8a6a30aa0dac28713da03fc4fe40ad824616b4056828d087a1114111805a81eb03d489f419b800611f45624147975a2e740068baf028e2d84195814716c2535c572414796e6066c572814703ce001c5d4861917562e443a8831f0681051e5b9819b0bca0c6497187ed2372051a0d4c1410405066e90c87ed220246e45c88147145a121c1ff8b8322ea12440728ba683330f9402e849b092e3cda0cac0192521004e01a80132559049e09384892195064e24885a683130eac1f494db060d056e314866b0c86066a0acc643225904ce0fc81ef20d504a6234846500a500860109027134640a2093cabb090a2ab208ec6b10009043e278801e82070c8c1618639078101161bc804528cd01de30e868c8067002435a402d81ee4d42004c6af057a0aec0048077018a) (ReplayFast.packedGroup 6 0x560058163000a005489f85cb02bd005600581710676058c197832b000a18340af81df042a031c039400f805e51c2005c017000a005412382a704560cec04a88f500161b7c0078e8f01a23baa007c24704561dec384800f1cbe4ccc1718038801f1c2c8f687090dee02c400780910ebe49cc06f400b802e001400a8247054e025419d800b00ca007c06d92731d3a0b8c0168e70803f0cec0028015048e002c04782410492369411b90408017059c00b8005002a091c153822b012a0cec00f800b1d1e3f6c07d93bd23c21d7a00fc01f1cfe212401cd2731d39007e3bd870b23da1c2437b80b1277e003c3af82e324e63f7a00bc005002a091c115833b012a23d47d08e7d01b6060438591ed01624efc0488f9102ce3b5a00ac0950676005c7d080151cfa036c47a81810e161bb400f82831dad007e0b38f9128fe3c7200bc32f000a49cc04a801f03de07f40328017065e0054002833b21123a74a2e908500723bc43bd80910e1647b4a12841d210100e619d8095003e07bc19781fd21125174842806b002e0054002820501d20afc0b9832b0072126c039401f802e0cbc00a833b012a001400f82e324e63a7406d803c803f005c00a833b012a23d400f86df13120bca00fc0950676059c179873f0e861bdc3868565228a39fa00bc32f06760014005833b000a025400b81ef24e6400200bc33b012a00b479e4015865e0054002809506764c1400b927301be035400f82e3007b1dec38586ed113a3d3200fcf1d02ba36247c84017800a077c98280170676025400f8d61042a4cf442f8faf03de3c740ae831726a1007e0028015012a0cec00f809d0d0e23d403f81310ef6184c765401f803e085403f892102623c9200fcd2b097a35f200bccab005624d200ac33b000a3e84005832f0676001404a81df1e7a04ec07b935103fa07bc82490010a26217a005c91b05b9001604a833b0666002c00b8fed03ea007c0338069000a3a3c79e803d002a3e8407b935105ba09dc47f802b295d00f600b833b06660254005801f00ce01a40028e8f00c23fb401e8da5208a01341c6838907064104819903b05220d249a38280802b025419d80170666002c00f806700d2001474780ed06fa369409e8057008e02341049041071e4122002cfed03ea001411c80490e820be400a82fb05a602a200fc2d3003d010e2d7883e803f025419d8005002e002c199831f0526010c4f089e3139e005431c82fb01520f6400489dd0b2215cc986801f100613bc8a9832f137e45bc0e381d30f82276a021c0450676001400b8fed06662d5c576863904723a3c076800b063e0cac1978aff14de543441688030012454c0408b4f0c1620fca64804304122d240da94a4808b005c19d8fed000a08e4747822d047636940058333063e0a4c18c804506560cbc8ea806f042216648d7880322a61eac13780d9208216dc19a8afa808b0cec0028319002e3fb411c8e8f012a07d4195887302ba3f6c0ff8f3c802f025419d801705a601140fa813700160ccc0c0870d0e860bcc02c82f881671fbc0f34059800a0c7c19591d50152274457f823b0c320d9c2a98504808b03c413e80d5067600140058333063e0a4c195816d02e602cc0e3820109a2079402c91d500de002431c83d9008a01cc05484df04e20842059c0f102da09f40b380db01c6025400b81f50676002c05a945d01fa3ad473e8e9d1cfe0b8c05940b5826e3f447f280b5210903f6078800b260903c606a833b0dbe01fc19d800b065e34ac04640b38ada076437f408d866a182c90e40498e2e47b411c91350161005e19d8017209602540058005065601247d382e305a601ba024c095026e0cec0964017865609dc26881c7002e025409b800b06760014199831f052647540378639009200241ec80a904221664a78820d22cd012610081c70526016441f82bf1dda3a6407880910462418c4e380b30fe1005e19d800b000a0ccc00b82fb0092080413b88a101520f640048059107e3d14170814d0229012619d8095062a005c17d800b012a0cec002833305a63d14054851c802f025419d8137000a3d1418d94130ead00560028fed06361d5c38c93d718d60634aa6900080170ae415a822b012a0cec00a813702560234024803d03ea005c0c0870b0e1a1c5c3a193d7035a31ac17c818d001612e4326954d0d9a0df428385372111005e046812b002a0cec06d80170b8a0f3473e8eab02e63acc21693e71ce1005e00a80e3012a0cec199812b011a01240b381370456092c1218173002e18043068e471ca630641e683d10e09005e127823721de43dc7e88fe5085a03ec08d83030dfe005c38e93d6809336fc07e80e301b6012207ecfa702ce3f746df81370456060442487090e16412c37b91ed184e11349de81731d324194125842d0eb2417a046c12b012a005409b82b9056e0a9c15a822b067604340c1870b03020354170807f01be080c1fe80fd011a0e6c1ca81e5120653520c1c6ed0e2e044c78e8f4505c607d40d28f4d031a23fa095c095002a0cec0b1816d030a04ac0c1818f1fbe3bc433d8f4c825704dc095418582da058c09b9149031a04ac0c1c137045607d40d287170e361c2c378818102260354765412d82c605b4095cfdd085e3bb200ac33b1fda005404a833b0456058c7ed812b04fe4002095d54d031a0f8479e4015812a)) (q (ReplayFast.packedGroup 6 0x200439d88030f6a18e446b81d3020a16c417684290f1502d61a8895a8163001c0194069838e44b43ec84ef00d1004e133801281530874009406380c6004a052c5af039500160028012814716bc08e40a1a386004a019c0330025027e1848012813b072400940999812004a04ac27b002502460908012811f16bc442408da496004a044c649002502162da801281030ca4009407f8b86004a03bc2d7002501d605b801280e70f8c009406fa926004a036c5af010101ae052801280d31e6c0094067a9f6004a032caa100250186505801280bb01d400940598b5e4cd2029c7910025013635780128093173400940458b8e004a01fc5bd002500f62cf80128073161c009402f8b0a004a015c5af0b1500a62ec8012804718641ec4021843a0caca6b8a270bfe181c0a9832b235615641198c43044a003400980230656054c11281570042119c02d402394ca049c9598a7114de4e4c14482210c7229d2010c00d0181007e2b8810e803317a404c40178cf20e7a009c01308ea005a00ac49101c9004e00986b10015004e00b80190812007c44684ef08ce005424881932ade0d8c330877d0b2a45c4009880126cd004e204864504a2004c5fa8b9f100e1cbc8818a34803f102423384912ade1984204864504a23044310801500261cbc62691030afe294c18c92cd0fea03ac00f8ad48033005c23386210cde005c00980190afe2c3200ccb5108ce102400c8141166600540098487237616540114019803200540098b3315f62c342a688250ea10066051912300422d4459980150052121c00c8b0c8053005400984870cfe1fb488091750df6198418f8226804755bc3304021a536004a00bc00d002e08640108c77189a00540099215028a18745a88cd11682440c3204021802e005410c801300424b5c0118a8f23061a3c2cc8aa7170e0c4c3488bdc80470054009802125ae0cda010c0170432004c30b85e50c3218741428019161a2d0400a821900260b4c00f802103be0cf418f87af0f3211e42a28c3b03da2ddc40391031421008600a815f03da06a454f401fa27e181c16995612af205240ea84c9032900662f080150026179490987ed259a460c3a891750d1e19842cc801914d60c4c35140198bc21a3c2cc831f16820cf400c8825000500660098619050a187415380190d222ffc0a4861e8033004c5b283190189005e00a801318be005c2008c33001a32f4245863724d6483414287990fee201434292670d2645d46548cb103961f6c5a080c3064e0c8c55f831317e9005600680150042070200ac01f172a004c00a8cad193e00845f484c106322c9c10d85790c3a2b449724015802a2fa49558b26802b00546568019193d005617d8b9509820c8400a4019972a0b0c00f8c570c7e544c00c401f803e00865a08b26803f11d45f481c108ce188464f8b9500262c9c0ca835102060c6410d882916c5006600992cd1851005e36d80128017002c1a14015956a449464f401380320c7c00a8c0f002e3274199832f19d22b4c5dd859920b2200c0098ccf08aa312a009c01500320ccc1118285002633a45dd8017063e0cbc569859920b2200c607830f028232ec64e87af0f32084c625955b0bde213c2c18a510a4a06dc0af80bb02aa011a00cc019050a005400994230445006640a8ce9002a12fc0098467002620546748cbb193a1ebc3cc80170812188462591850282057c4b584910041005e0e8800d19d1004e5dd8013002b054c97f8b4e802731d40068ce9181e0c8c6258cbb0aae3272007c05d03323e0424c8f34801318b431b817e800b006400980052a36007c0098005024605bc9c6800927220332004c005001e00249c68013002a04a415c82b1002e238200fc019000a1c440094019802604a40078005003212443d681b300a50066002801505720ac4004816102d2519c1e683730466007a00ac6ad0f65004e00480150046004c4a7801902ca05841ed4019802a0024009894f00460ae40af94d9295e02843274013843a00540118019000a002400780130052106418488e10056002415882b911c2120c45383d9005a01dc26386190b464a8421f8084805b2d5c4168afe80570ae48e28005067e16fc158800902f2558c0a088a7094e0f648ea8505015218cc9838afe80530014007801305720ac40ad8aef15ba2bb446d8a5a804700149c64019800a173c19f4015800a004c10e80150032003c15c82b1000a008c98294af014200ac47f859f067e4e3435385cf04e6193c20f86012809008e029800502be4e340118165027d008e15c82b10012001400fc073002f205c01083d923aa02a4037832704210056044800b0ba616fc2e48015002e20f40af401780320ae415d82bd260a52bc0158029083e0e4c03640158016003c00a85d305720ac4004800502f2054c03988170042008c1ec91d50e2601743aa828b11f9005600585cf0ba60ae40078089057a00fc8e2837d056200240028483043a238412c8141002a0f648ea80a900de1414319821103da0c9c4864015825e02f40b484f904d2289447281130de21bb48e7870b17ee027a009c6ad067d003e15c82bb057a002c2e485cf0b7e50c489f82d30c1a065c00982a90372057a005c33f000b002c0b18005001e091c0af400f8016001400a813d002e03d40078124802f002c0028205002a081c0b6843d07b9) (ReplayFast.packedGroup 6 0xef41dd84c326d2128c3c5838b0bd617cc06e81fb02724b4441c88c28157007c24380ab003903460a7811f02f20f540ba40798b22007403c95530a9a007c0a08487230a02ac75380d080f300741d5956100f20c4c2c8801f090e02ac922817117c2083c5104171875619d424381f1248a0cb45c5832317c100662f1801882df001c062416981660a6407e40bd817a002a048c1e918010106048809e801b003402040d5801a0352016c00d00590596006825c82c7003426f403b801a00ea0b0c00d03ed0566006888882af00342804153801a17e200dc00d00350536006850e829300341a74145801a11fa09ec00d0e0904ee006843e826f00344534131801a4752097c00d066104b600691de825700345024129801a26ea093c00d19ad049600689b682430034577411d801a2f0208dc00d150504660068bb6822f00345674115801a2ab2089c00d163d043e0068ad8821b003466a4105801a3052081c00d194503f60068a7081f700345b540f7801a2fba07ac00d165903c60068aba81db003464c40eb801a2e6a074c00d178503960068cea81c7003456d40e1801a31f206fc00d182d036e0068ce281b3003452c40d7801a3292066c00d16ad03160068b4a8173003458040b3801a278a052c00d14ad027600689cc812b0034517407d801a2932032c00d180500de0068ac8804b00346484021801a2d0a00fc00d004a02cc00f8005006e00845a08bfb16be0194abc800280cb15e430e9269235d008601b8af70152007e01b801f000e2bda00fc00d004a010c18980210656054c8d5820b00ca01f414c801f174a1b6465b401f8626008403e829900ca2d040218025003e2cc203ec00d00ca0c4c0108c6d004a28ec0ad8a3309e2235a032ca270c0e0cac1198313017100de17d8037018a0a1c0588b20806f003401b8b39003a00340328a45035e001c01b807d18ca10240128cc30c3a055403a8ac50426095c0068025198615e44598015196d01f60068025006e330c30e807d0586477c254863f08021f5c3f992190039019600680371476003401b807d00ca18cc14380b116710196006803719860c64012861d00fa0b0c8ef84a90e9204443f987ed012a1f5c88d8401232e1d4c632403780fa0bec01280ff050e02c404e861d014a01941b3801d0a1200dc8df8a1a80cb027405280250c3a01f4191945b00c90296012861d00fa03fc143832328b6013204ec07d01fe0a1c0588b3680fb2e8c03e809d15c6001c0029578813b00740128b8f14f20eac2cc8213013901f60068ba4804b0034012828700fa14c45a08b2e80fb02cc01280a500fa0332062c00d018a2f92066c007016f001419e407d801a00745a080b722060a1c30c832f03361a3403e40b7801a0a1c5fd910314762e941618007000a18640668110814b0094006806f11c1009605980b1016e0364636806d01ae02940128ae315ee2cc4191945b261a1ffc3a5919510060c8c16185730bca0074590823502060c049cd40a5801a029403640d995c6035c4eb806d0b2215cc4038af700860c4c9c48a651006083414c80d922a609ac27794c9038e1f0459840d7801a2ce205bc0b1165d02ce59b800d168214a4058828681472254126409d8ce6078a04ac0430a71023e0108002808300740eb8ca4806700340038b56803b010400e800d18a50076006808f008200740f68b4116250076020801d05862df200ec041162600cc628861918720bec0028b7d185e02548818a17063212ec0d88111003a0504293854d066d02560208c2f0c66310437383ff08020cdc04a9579154502560208519002a311a03ac005065e01d410b809d0141023e02081e0811b0134032406d807a0252020c06d01520102036c06d01b602340518041008631b46d080b30ffd01b6020848302a619f41898a2718da0cac28693530bfe181c1678157235605ec03680e10ac2023c0e640a3800e070a046c041010b001c037c1530c4a31b419593530466189c8d54065800a00f40378085011901060328b0500ca01042438b068083028c0f686910ffe1fbc06d8065116a499c58480db06461a443ff830513a6162458380ff07b221d443c956114be010419b80b703762c2a05bc69110021cec40187b501fe0c8c31c88d703a6041417687dd236e0ba41c2811701ae07e405b85108083124432284090082283c58540a395be019605880db01be07b43448065078e0c6446d80a32af229ca032c00701be2de431680db03da038c3f087df0fde4404a868a7300ca499c0a340e381b6037c5bc86190c5a1a2407184ef0ca6114c8818195028e0d440e740e3aac2036c06f8991028e15e45bc86190c5a2dc40f68a73064a15240df40df83da03fc19180db0162001c143800502060c6450980d3187a18742bc8553037d036e34480db0b562d0458840db81622c4206cc63903e503560bf848911550346347917510e1031e33581590acd031608c8c86808702a4021831f001a0c4c0a9929500422d5c1938aec80870c7c9c8800d0626054c6219295062200848d585610ab2181c2ff80cd052623fca3880c50412010c0af40c589ce133c06380d1064e051c30e8ae1018a2b9a068c593168618747268b4a819b0c7c19e40c795c60c9c59c406d85aa01b419e40c58c6a09e2061c0230d05028e05180048183008c33f40bd801a0a3205bc4892712))) (q (q (ReplayFast.packedGroup 6 0x1c204800b009a00140198001020603ac00a805701da03c402580950a32009488180f4800300cc0008007000a000c069801d009e1fcc3ce803924c20554522807500e21024005804d002a008c0878117006e040489f84530c0e016a011c007000a000c069801d009e15fc01c926102aa291403a862918da10240238022809f001c005804d24ce4a14086404784260eac3fa87ed0eea059488d87c30282057c05780bb077e011c1a888d28047001c005804d020a03ec02a851900c9000e003800b009a31b42048023002a558400e92190fea03f405c857f042622cc0624001806604b400080b3000e02a400380530fe61fb42048005002a015c05c800702761604005804d0046083c0d88111029204dc08c811b0956165c95d84770f750006003800500ae001c00e83ab006605845a08409001601340018619020a0294087811d063200540a68000800700cc0b0801d1682102490c87f50006013c0958015042622cc03e404f809e015418c80a7002a046202ac0150211000e00e92190fda446c5a080330236000c04e849105860c6410787a90222050418f94d902f5014e003800b009a008c06181e700de04c2025c03301e203d4003800b009a00cc081861901d62d0407b8319014d00ce0038033063e02da019c007000a015c00f80330ea20072019c007081200cc3ff87ef000a012c195833c80970074010c0070016013400292850afe14bc01080c101a63232021c007015100ce003800b009a007c37d91a5002a166ca788ab28053001c002805680432fac51588db156d005e12280ee801b001c00b806d006600a4006801d01c2007c06b800701b6001401080d9002e00bc0a580e3007a033c19795310131003601480e507ca007c00680e08067001c01480e1000a039400b806107ca007c006c457001900a60968421009603a407286330042036400b8129024a00742c180430052038c08f802b01b612ac0e985972332153c8838297052a03343d88b4109b6037c27e82c30e7a1fec460878905da0bc4275402b800e019a014c00701ca005c01583510052019c06d402b800e005c3128005004201fc035802b000e005c312802100fe01ac017938f000a06f409a846900820324a314029800e03a43198017005e00cc2778029244500ce019804b80420364106820f01c60c4c06f4033800e0074021812d000a012c2cb80328097008406c8583095603a43dd91070ee61ec41dc84d91a8e0f941b1826101c5010e1d580d68053001c01080d9002e00742c18351000a00bc01e8029025a035c1f283ab07721ddc1e2803380ae038a015c32f014100860669103002f001c0748127002e00e4002802100160134072861b003a15ec066807124c229140158561042e06ac071943105a60fb40d080db09e61e9ca44402b800e001400b8039019a498489f94310c1a0172010c007002e035c046801f01d2008406f82c301c2049c072825b003900866368017800e03640668021024e0394002857d01d22d0489f80a305a6037c303801d01ae45041d5805301b655e4279801701c5008605880cc800f012c019804b000e016403c801f00aa079c3fa87ab22a61ca402f8593005615cc05e81690166008498484c3041a13bc27880c50c86500c2d281c70dde09b402186e3026208fa03cc61d0041017e0258007005603f202cc085000e012c05c800700aa012c09880590056017c2f1812101fa02cc09b8593045e007202fc04b0ae600ac003813b00aa04c434087f50fda1dd488d807b00f2021c00380bd0a2a015400f805f272a1f0203dc09d028a0ea203cc58f095601642b9820f109e007202fc0bd00b201ec05a801c80b3012c00380f480af0cbc0678491015a05f2015c31300aa012c00381310ae6007c01584ef2af20a4c34287f50f560b1400e402b8626015402580070262007c1978573017a00741f486850fea1dd4abc8293092615142c6858f07720d4427a807b0056031400f801d07d20cbc05e8643299e0dbca01805900ae09d40ee8e0d01a2017a02ac08f000e01e40258021022602f42928589036e188432293e906ba055402a8047017609542b4810703b5023e00e801f00f2097c04780ab017a124404980868157164c02595610229023e00f825f0c3a01e42b9804b04c613bc04392c1000e044a043c04b02dd01e600380790ae619fc3f691b9003e012c00e921f01e901e6025800701ea007c30e80070096007401085890bca15cc2428bdb07d2487c3e587eb0f2e02bc3ba928b28ae03f41a8859326f60642025c59100f2007c05580870c6e167424482211006200440285e5000e1eac3c286c3009621f400e83e908664da4261849f03f6102a043c08700f2001c58a4087803e023c18f808701ba4e22043c08f06560cbc18f80ab00f2164405e8b5d010e2b840ad911d035e051c94694ff1725023e06380790272010c49f8b5d064e023a09cc409017a119c03c81391b424e248d28483031504e600f80dd803a02f440187ab26d213bc44640c7803a007c1f48491019e53bc06380ad843e02b2063c491019e1eb4ab08313015601e42c880bd05260aac15780570926068c1b68c3f0a0a0e6436b8629018d02ae03c8007165501e603c80ab01ba047e021801a81bb007c24380ab0b2202f432687af1b421b0c3bb880310021eac39d801d0aea155c1f48189065a) (ReplayFast.packedGroup 4 0xb243068007286200f402883df02ce050c0d3815e8027001c005913f0592183400082d3168250c4026800502d60cbc01e805102be018c00981a705ea0224017813501160712006c007001a002c0268159000203d490a81128033001c05b4003827a0006003800b009a0004001802318da00a400d8153004a00b4006801f090e4af440187af0f3231b400c802b230a0072015c00d003a0cb4201800d065a115420288f7005500b6006809119a500ae00685990af6115442788f3012d0096003800d0016007c243804d18da00a400d8153257a200c3da87af0f3200748c2800702821894005804d18da00342048005005600ec034849110b60094091810b02ee181c97480cb017e11a40204025800e1894881803905a200d40cf81ea8047008c00e8025168201ba012c007001601340188007003e0034243800b009a00141d58583005a1ffc8ca955b0bd617bc012403180620032016c007003e003400280328047001c00f800d000a008c5a0801d005a00ce37d8057023d00b600383ab003e0034243800b009a1ffc8ca955b0bd617bc0198a55005a280a019c007001a002c02680050b0600964218024805b001c00688030016013400280ff028e1154012c05702a5008e0218015800e002c026802c8007001c000800b009a055c5a08b2a8003)) (q (ReplayFast.packedGroup 3 0x10744949405004e003c0af8077002d003e003813500160b4c20e8b410286020c1978013227e1834002801f02a205740ce80f305b20d2c040800f01f2094a00dc007002204d400c8013000a00e40389103148a03cc271835b0696006c0b3816d02be04fc073401b800e01ca00bc00f01f20a3c1294011800e002c00c82d3065e49cc009913f0592181c160860d000200745a094310c520c7c0268005003e114c11e801b007e011402483a100ba139c494820b002e057c0a0816708f610640ce809f0456004406a8163025e0c342bd861b0e9a1fec3ce87f9020219fc01d4011800e026c002813314c6004200dc013227e) (ReplayFast.packedGroup 2 0x320cac002831f003e000c00e800d00021d4400a4001800e0004005804d00320cac18f832f000a000c00e800d00121a4c3ff87ef0042055a002c0070032004c005913f0c0e183400082d3000a007c1979273002204d4041801b0286))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27540 : (runProg 6 (evenMask 217) (s27540,get4 s27540 0) p27540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h64 h74 h78 h79 h91 h92 h94 h96 h103 h106 h110
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2387 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27540 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R (R Z7422 u64 64) u80 80),(R u1 Z4 1)⟩,⟨(R u68 Z1002 68),Z5110,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2095 57),(R Z5575 u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2935 121),(R Z6534 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z168 68),(R (R Z4284 u26 26) u109 109),(R Z7611 u64 64),(R u68 Z168 68)⟩,⟨Z1167,(R (R Z5220 u91 91) u126 126),Z1167,Z1167⟩,⟨Z2321,(R (R Z5819 u109 109) u112 112),Z2321,Z2321⟩,⟨(R Z3180 u64 64),(R Z6779 u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4484 u102 102) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1455,(R Z5339 u26 26),Z1455,Z1455⟩,⟨Z2677,(R Z5989 u94 94),Z2677,Z2677⟩,⟨Z3430,Z7003,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4682,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u4 Z1825 4),(R (R Z5474 u91 91) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2762 53),(R Z6294 u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3716,(R Z7158 u74 74),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4162 u112 112),(R (R Z7450 u80 80) u94 94),(R u65 Z24 65)⟩,⟨(R u117 Z1064 117),(R Z5163 u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2189,(R Z5679 u102 102),Z2189,Z2189⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6597 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4322 u91 91) u102 102),(R (R Z7692 u92 92) u94 94),(R u65 Z208 65)⟩,⟨(R Z1203 u32 32),(R (R Z5256 u102 102) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5835 u109 109) u126 126),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3259,Z6826,Z3259,Z3259⟩⟩,⟨⟨(R u79 Z526 79),(R Z4510 u102 102),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1564,(R (R (R Z5390 u26 26) u109 109) u112 112),Z1564,Z1564⟩,⟨Z2704,Z6070,Z2704,Z2704⟩,⟨Z3501,(R Z7056 u74 74),Z3501,Z3501⟩⟩,⟨⟨Z864,Z4710,Z864,Z864⟩,⟨(R u68 Z1862 68),(R (R Z5491 u91 91) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2836 117),(R (R Z6345 u64 64) u80 80),(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3759,(R (R Z7201 u64 64) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4188,(R (R Z7478 u64 64) u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1103,Z5180,Z1103,Z1103⟩,⟨Z2230,(R Z5697 u102 102),Z2230,Z2230⟩,⟨(R u121 Z3026 121),Z6666,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R Z4362 u91 91) u126 126),(R (R Z7747 u64 64) u94 94),(R (R Z303 u15 15) u39 39)⟩,⟨Z1235,(R Z5295 u112 112),Z1235,Z1235⟩,⟨Z2582,(R Z5851 u112 112),Z2582,Z2582⟩,⟨Z3335,(R (R Z6891 u74 74) u94 94),Z3335,Z3335⟩⟩,⟨⟨Z599,Z4619,Z599,Z599⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),(R (R Z5406 u26 26) u126 126),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R u53 Z2726 53),(R Z6149 u74 74),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3582,(R Z7089 u74 74),Z3582,Z3582⟩⟩,⟨⟨Z914,(R Z5058 u91 91),Z914,Z914⟩,⟨(R Z1950 u46 46),(R Z5507 u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2895,Z6402,Z2895,Z2895⟩,⟨Z3806,Z7259,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4240,Z7555,(R u4 Z147 4)⟩,⟨Z1135,(R Z5199 u26 26),Z1135,Z1135⟩,⟨(R Z2266 u42 42),(R Z5799 u112 112),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3092,(R Z6731 u74 74),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z351 4),Z4402,(R Z7795 u64 64),(R u4 Z351 4)⟩,⟨Z1347,(R (R (R Z5319 u26 26) u91 91) u109 109),Z1347,Z1347⟩,⟨Z2649,Z5867,Z2649,Z2649⟩,⟨Z3382,(R Z6938 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z742 79),(R Z4650 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1761 u102 102),(R Z5425 u91 91),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2745 117),(R Z6232 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3633,(R (R Z7123 u74 74) u92 92),Z3633,Z3633⟩⟩,⟨⟨Z966,(R (R Z5086 u26 26) u126 126),Z966,Z966⟩,⟨(R u103 Z2028 103),(R Z5557 u126 126),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u57 Z2914 57),Z6466,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3859,(R (R Z7352 u64 64) u92 92),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3914 u91 91),(R Z7429 u80 80),(R u1 Z9 1)⟩,⟨(R u68 Z1015 68),(R (R Z5130 u102 102) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5579 u126 126),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2939 121),(R Z6545 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4294 u26 26),(R Z7632 u64 64),(R u68 Z172 68)⟩,⟨Z1177,(R Z5227 u109 109),Z1177,Z1177⟩,⟨Z2407,(R Z5823 u109 109),Z2407,Z2407⟩,⟨Z3211,(R Z6785 u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z431 65),(R Z4491 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1471,(R (R Z5357 u26 26) u102 102),Z1471,Z1471⟩,⟨Z2681,Z6006,Z2681,Z2681⟩,⟨Z3469,(R Z7030 u64 64),Z3469,Z3469⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4689,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1833 4),(R Z5478 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2786 117),(R (R Z6305 u80 80) u92 92),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3726,(R Z7164 u74 74),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4171,(R Z7458 u80 80),(R u65 Z28 65)⟩,⟨Z1070,(R Z5168 u109 109),Z1070,Z1070⟩,⟨Z2198,(R (R Z5683 u102 102) u109 109),Z2198,Z2198⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6610,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4336 u91 91),(R (R Z7717 u64 64) u92 92),(R u65 Z218 65)⟩,⟨Z1212,Z5282,Z1212,Z1212⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5839 u112 112),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3295,(R (R Z6847 u64 64) u94 94),Z3295,Z3295⟩⟩,⟨⟨(R u4 Z548 4),(R Z4594 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1581 96),(R (R Z5394 u26 26) u109 109),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2709,(R Z6098 u64 64),Z2709,Z2709⟩,⟨Z3531,(R (R Z7070 u74 74) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R Z888 u26 26),Z4719,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u53 Z1877 53),(R Z5495 u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6354,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,⟨Z3776,Z7220,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4206 u102 102),(R (R Z7488 u64 64) u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1115,Z5184,Z1115,Z1115⟩,⟨Z2237,(R Z5702 u102 102),Z2237,Z2237⟩,⟨(R u121 Z3037 121),Z6678,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4368 u91 91),(R (R Z7758 u64 64) u94 94),(R u79 Z315 79)⟩,⟨(R u121 Z1270 121),Z5302,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2602,(R Z5855 u126 126),Z2602,Z2602⟩,⟨Z3351,(R Z6899 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4626 u109 109),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u65 Z1689 65),(R (R Z5410 u26 26) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2731 53),Z6170,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3589,(R Z7101 u74 74),Z3589,Z3589⟩⟩,⟨⟨Z922,Z5067,Z922,Z922⟩,⟨(R u103 Z2008 103),(R (R Z5525 u102 102) u112 112),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2900,Z6414,Z2900,Z2900⟩,⟨Z3826,Z7275,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4248 u126 126),Z7573,(R u4 Z156 4)⟩,⟨Z1148,(R Z5203 u26 26),Z1148,Z1148⟩,⟨(R u106 Z2272 106),Z5804,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3101 u92 92),(R (R Z6737 u74 74) u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u68 Z366 68),Z4407,(R Z7807 u64 64),(R u68 Z366 68)⟩,⟨Z1363,(R (R Z5323 u26 26) u91 91),Z1363,Z1363⟩,⟨Z2662,(R Z5871 u126 126),Z2662,Z2662⟩,⟨Z3390,(R Z6944 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u79 Z746 79),(R Z4660 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1789,(R (R Z5429 u91 91) u126 126),Z1789,Z1789⟩,⟨(R u117 Z2750 117),Z6246,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3642,(R (R Z7132 u74 74) u94 94),Z3642,Z3642⟩⟩,⟨⟨Z970,(R Z5093 u91 91),Z970,Z970⟩,⟨Z2044,(R Z5562 u109 109),Z2044,Z2044⟩,⟨(R u57 Z2920 57),Z6486,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3866,(R Z7403 u80 80),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4127 u26 26),(R (R Z7436 u80 80) u92 92),(R u1 Z13 1)⟩,⟨(R u53 Z1036 53),(R Z5134 u102 102),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u121 Z2125 121),Z5583,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),(R Z6557 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4302 u26 26),(R Z7647 u94 94),(R u1 Z176 1)⟩,⟨Z1181,Z5231,Z1181,Z1181⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z5827 u109 109),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨(R Z3233 u64 64),Z6798,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R Z4498 u102 102),(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R Z1496 u94 94),(R (R (R Z5361 u26 26) u102 102) u126 126),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2692,(R Z6028 u64 64),Z2692,Z2692⟩,⟨Z3475,(R Z7041 u74 74),Z3475,Z3475⟩⟩,⟨⟨Z833,Z4699,Z833,Z833⟩,⟨(R u4 Z1838 4),(R (R Z5482 u91 91) u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2808 53),(R Z6313 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3733,(R Z7187 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4178,(R Z7466 u80 80),(R u65 Z32 65)⟩,⟨Z1084,(R Z5172 u112 112),Z1084,Z1084⟩,⟨Z2212,(R (R Z5687 u102 102) u112 112),Z2212,Z2212⟩,⟨(R u57 Z3002 57),(R Z6628 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4344 u91 91) u112 112),(R (R Z7722 u64 64) u92 92),(R Z249 u14 14)⟩,⟨(R u96 Z1217 96),(R Z5286 u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5843 u112 112),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R Z3311 u112 112) u126 126),Z6881,(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨(R u4 Z557 4),Z4604,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1588 96),(R (R Z5398 u26 26) u112 112),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2715,(R Z6118 u74 74),Z2715,Z2715⟩,⟨Z3543,(R (R Z7074 u74 74) u80 80),Z3543,Z3543⟩⟩,⟨⟨Z897,Z4725,Z897,Z897⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5499 u91 91),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2878,Z6366,Z2878,Z2878⟩,⟨Z3786,(R Z7227 u92 92),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4219,Z7510,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1124 u94 94),(R Z5188 u126 126),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2241,(R Z5706 u102 102),Z2241,Z2241⟩,⟨Z3072,(R Z6706 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z334,Z4388,(R (R Z7768 u64 64) u94 94),Z334⟩,⟨(R Z1282 u91 91),Z5307,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2610,Z5859,Z2610,Z2610⟩,⟨Z3357,(R Z6907 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4636 u109 109),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1712,(R Z5414 u26 26),Z1712,Z1712⟩,⟨(R u117 Z2737 117),(R Z6193 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3596,(R Z7110 u74 74),Z3596,Z3596⟩⟩,⟨⟨Z932,(R Z5074 u26 26),Z932,Z932⟩,⟨(R u103 Z2013 103),(R Z5529 u102 102),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2904,Z6438,Z2904,Z2904⟩,⟨Z3830,(R Z7282 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4258 u26 26),(R Z7586 u92 92),(R u68 Z160 68)⟩,⟨Z1154,(R Z5207 u26 26),Z1154,Z1154⟩,⟨(R u106 Z2284 106),(R Z5809 u126 126),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3105,(R (R Z6747 u64 64) u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u68 Z379 68),Z4412,Z7825,(R u68 Z379 68)⟩,⟨Z1404,(R (R Z5328 u26 26) u102 102),Z1404,Z1404⟩,⟨Z2667,Z5954,Z2667,Z2667⟩,⟨Z3417,(R Z6970 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4666 u112 112) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1799,(R (R (R Z5447 u91 91) u102 102) u112 112),Z1799,Z1799⟩,⟨(R u53 Z2754 53),Z6262,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3651,(R Z7143 u74 74),Z3651,Z3651⟩⟩,⟨⟨(R u4 Z980 4),(R Z5097 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2050,(R Z5566 u112 112),Z2050,Z2050⟩,⟨(R u57 Z2927 57),(R (R Z6494 u92 92) u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3875,(R (R Z7412 u80 80) u92 92),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4143 u102 102),(R (R Z7442 u80 80) u92 92),(R u1 Z18 1)⟩,⟨(R u117 Z1056 117),(R Z5157 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u110 (R u106 Z2173 106) 110),(R (R Z5672 u102 102) u109 109),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u57 Z2947 57),(R (R Z6568 u64 64) u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4307 u26 26) u126 126),Z7676,(R u1 Z193 1)⟩,⟨Z1186,(R Z5249 u102 102),Z1186,Z1186⟩,⟨Z2461,(R Z5831 u109 109),Z2461,Z2461⟩,⟨Z3243,(R Z6805 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R Z514 u15 15),(R Z4504 u102 102),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1509,(R Z5384 u26 26),Z1509,Z1509⟩,⟨Z2698,Z6050,Z2698,Z2698⟩,⟨Z3491,(R Z7048 u74 74),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z849 65),Z4705,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1854 68),(R (R (R Z5486 u91 91) u109 109) u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2821 53),(R Z6326 u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3739,(R Z7196 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4183 u126 126),(R Z7472 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,(R (R Z5176 u112 112) u126 126),Z1093,Z1093⟩,⟨Z2221,(R (R Z5692 u102 102) u112 112),Z2221,Z2221⟩,⟨(R u57 Z3012 57),Z6646,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4356 u91 91),(R Z7733 u94 94),(R u78 Z262 78)⟩,⟨(R u96 Z1223 96),(R (R Z5290 u109 109) u126 126),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2560,(R Z5847 u112 112),Z2560,Z2560⟩,⟨Z3323,(R Z6885 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z564 4),Z4612,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u79 Z1599 79),(R (R Z5402 u26 26) u112 112),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u53 Z2721 53),(R Z6137 u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3550,(R (R Z7079 u74 74) u80 80),Z3550,Z3550⟩⟩,⟨⟨Z905,(R Z4730 u126 126),Z905,Z905⟩,⟨(R Z1945 u46 46),(R Z5503 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2885 u64 64),Z6390,(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3799,(R (R Z7247 u64 64) u92 92),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4228 u112 112),(R Z7522 u94 94),(R u4 Z143 4)⟩,⟨(R Z1128 u94 94),(R Z5192 u126 126),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2249,(R (R Z5794 u109 109) u126 126),Z2249,Z2249⟩,⟨(R Z3077 u64 64),(R Z6716 u80 80),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4396 u112 112),Z7785,(R u4 Z341 4)⟩,⟨(R (R Z1338 u74 74) u92 92),Z5311,(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,⟨Z2634,Z5863,Z2634,Z2634⟩,⟨Z3375,(R Z6933 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4642 u109 109) u126 126),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1738 u42 42),(R (R Z5419 u91 91) u102 102),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2741 117),Z6214,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3603,(R Z7116 u74 74),Z3603,Z3603⟩⟩,⟨⟨Z941,(R Z5082 u26 26),Z941,Z941⟩,⟨(R u103 Z2024 103),(R Z5552 u112 112),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2908,(R Z6450 u92 92),Z2908,Z2908⟩,⟨Z3839,(R Z7295 u80 80),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4267 u26 26) u102 102),Z7600,(R u68 Z164 68)⟩,⟨Z1161,(R (R Z5215 u91 91) u112 112),Z1161,Z1161⟩,⟨(R Z2316 u46 46),(R Z5814 u126 126),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6758,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4416 u126 126),(R Z7842 u64 64),(R u1 Z392 1)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5334 u26 26),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2672,Z5974,Z2672,Z2672⟩,⟨Z3424,(R Z6986 u92 92),Z3424,Z3424⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4676,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u103 Z1808 103),(R (R Z5451 u91 91) u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2758 53),Z6282,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3691,(R Z7150 u74 74),Z3691,Z3691⟩⟩,⟨⟨(R u4 Z987 4),(R Z5101 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2062 103),(R (R Z5570 u112 112) u126 126),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u121 Z2931 121),(R Z6514 u92 92),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3879,(R Z7417 u80 80),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3884,(R (R Z7423 u80 80) u92 92),(R u1 Z5 1)⟩,⟨(R u68 Z1006 68),(R Z5113 u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2100 57),Z5576,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2936 121),(R Z6537 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4287 u26 26) u112 112),Z7621,(R u68 Z169 68)⟩,⟨Z1172,(R Z5221 u91 91),Z1172,Z1172⟩,⟨Z2401,(R (R Z5820 u109 109) u112 112),Z2401,Z2401⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6780 u80 80),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4486 u102 102) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1459,(R (R Z5354 u26 26) u102 102),Z1459,Z1459⟩,⟨Z2678,(R Z5990 u94 94),Z2678,Z2678⟩,⟨Z3441,(R Z7015 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4684,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u4 Z1827 4),(R Z5475 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2763 53),(R Z6298 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3718,(R Z7160 u74 74),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4166,(R (R (R Z7452 u64 64) u80 80) u94 94),(R u65 Z25 65)⟩,⟨(R u117 Z1065 117),(R (R Z5165 u109 109) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2191,(R (R (R Z5680 u102 102) u109 109) u112 112),Z2191,Z2191⟩,⟨(R u121 Z2976 121),(R Z6598 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4324 u91 91) u102 102),(R (R (R Z7696 u64 64) u92 92) u94 94),(R u65 Z212 65)⟩,⟨Z1205,(R Z5257 u102 102),Z1205,Z1205⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5836 u109 109),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3260,(R Z6833 u92 92),Z3260,Z3260⟩⟩,⟨⟨(R u79 Z532 79),(R Z4512 u102 102),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1566,(R (R Z5391 u26 26) u109 109),Z1566,Z1566⟩,⟨Z2705,Z6074,Z2705,Z2705⟩,⟨Z3503,(R Z7066 u74 74),Z3503,Z3503⟩⟩,⟨⟨Z871,Z4712,Z871,Z871⟩,⟨(R u68 Z1863 68),(R (R (R Z5492 u91 91) u112 112) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2843 117),(R (R Z6346 u64 64) u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3760,Z7209,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4190 u26 26),(R Z7481 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1105,(R Z5181 u126 126),Z1105,Z1105⟩,⟨Z2233,(R Z5698 u102 102),Z2233,Z2233⟩,⟨(R u121 Z3027 121),(R Z6669 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4363 u91 91) u126 126),(R (R Z7753 u64 64) u94 94),(R Z304 u39 39)⟩,⟨(R u57 Z1248 57),(R (R Z5296 u112 112) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2584,(R (R Z5852 u112 112) u126 126),Z2584,Z2584⟩,⟨Z3337,(R Z6892 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z618,Z4620,Z618,Z618⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R Z5407 u26 26),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,⟨(R u53 Z2727 53),(R Z6150 u74 74),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3583,(R Z7093 u74 74),Z3583,Z3583⟩⟩,⟨⟨Z915,Z5059,Z915,Z915⟩,⟨(R u103 Z2004 103),(R (R Z5508 u91 91) u126 126),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2897,(R Z6406 u92 92),Z2897,Z2897⟩,⟨Z3808,Z7262,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4244,(R Z7556 u64 64),(R u4 Z152 4)⟩,⟨Z1137,(R (R Z5200 u26 26) u109 109),Z1137,Z1137⟩,⟨(R Z2268 u42 42),(R (R Z5800 u112 112) u126 126),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3095,(R (R Z6733 u74 74) u80 80),Z3095,Z3095⟩⟩,⟨⟨(R u4 Z352 4),Z4403,(R Z7796 u64 64),(R u4 Z352 4)⟩,⟨Z1349,(R (R (R Z5320 u26 26) u91 91) u112 112),Z1349,Z1349⟩,⟨Z2659,(R Z5868 u126 126),Z2659,Z2659⟩,⟨Z3384,(R Z6940 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u79 Z743 79),(R Z4654 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R Z5426 u91 91),Z1765,Z1765⟩,⟨(R u117 Z2747 117),(R Z6234 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3635,(R (R Z7126 u74 74) u92 92),Z3635,Z3635⟩⟩,⟨⟨(R Z967 u91 91),(R Z5087 u26 26),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2029 103),Z5558,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z2916 57),Z6470,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3860,(R (R Z7361 u64 64) u94 94),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3926 u102 102),(R Z7431 u80 80),(R u1 Z10 1)⟩,⟨Z1023,(R (R Z5131 u102 102) u112 112),Z1023,Z1023⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5580,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2940 121),(R Z6546 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4295 u26 26),(R Z7637 u92 92),(R u68 Z173 68)⟩,⟨Z1178,(R Z5228 u112 112),Z1178,Z1178⟩,⟨Z2413,(R Z5824 u109 109),Z2413,Z2413⟩,⟨Z3230,(R Z6787 u80 80),Z3230,Z3230⟩⟩,⟨⟨(R Z436 u74 74),(R Z4492 u102 102),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1472,(R (R Z5358 u26 26) u102 102),Z1472,Z1472⟩,⟨Z2683,Z6010,Z2683,Z2683⟩,⟨Z3470,(R Z7035 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4691,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1834 4),(R (R Z5479 u91 91) u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2805 u102 102) u126 126),(R (R Z6306 u80 80) u92 92),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩,⟨Z3727,(R (R Z7166 u64 64) u74 74),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4174,(R Z7459 u80 80),(R u65 Z29 65)⟩,⟨Z1076,(R Z5169 u109 109),Z1076,Z1076⟩,⟨Z2200,(R (R Z5684 u102 102) u109 109),Z2200,Z2200⟩,⟨Z2999,Z6618,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4338 u91 91) u109 109),(R Z7718 u92 92),(R u65 Z219 65)⟩,⟨(R u96 Z1213 96),(R Z5283 u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5840 u112 112),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u96 Z3297 96),(R Z6868 u64 64),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4596 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R (R Z5395 u26 26) u109 109) u126 126),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2710,(R Z6100 u64 64),Z2710,Z2710⟩,⟨Z3538,(R (R (R Z7071 u74 74) u80 80) u92 92),Z3538,Z3538⟩⟩,⟨⟨(R Z889 u26 26),Z4720,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u53 Z1879 53),(R Z5496 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2847 117),(R Z6358 u92 92),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3778,Z7221,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4208 u102 102),(R Z7500 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1118,(R Z5185 u126 126),Z1118,Z1118⟩,⟨Z2238,(R (R Z5703 u102 102) u126 126),Z2238,Z2238⟩,⟨(R u121 Z3039 121),Z6682,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),(R Z4374 u102 102),(R Z7760 u94 94),(R u103 (R u79 Z316 79) 103)⟩,⟨(R u121 Z1271 121),Z5303,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2605,Z5856,Z2605,Z2605⟩,⟨Z3352,(R (R Z6900 u64 64) u74 74),Z3352,Z3352⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4628 u109 109),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u65 Z1692 65),(R Z5411 u26 26),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2732 53),(R Z6174 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3591,(R Z7105 u74 74),Z3591,Z3591⟩⟩,⟨⟨Z924,(R Z5071 u126 126),Z924,Z924⟩,⟨(R u103 Z2009 103),(R Z5526 u102 102),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2901,Z6418,Z2901,Z2901⟩,⟨Z3827,(R Z7277 u64 64),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4250,Z7575,(R u4 Z157 4)⟩,⟨Z1151,(R Z5204 u26 26),Z1151,Z1151⟩,⟨Z2276,Z5806,Z2276,Z2276⟩,⟨(R Z3102 u92 92),(R Z6740 u74 74),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u68 Z367 68),Z4408,Z7818,(R u68 Z367 68)⟩,⟨Z1364,(R (R Z5324 u26 26) u91 91),Z1364,Z1364⟩,⟨Z2663,(R Z5872 u126 126),Z2663,Z2663⟩,⟨Z3412,(R (R Z6945 u64 64) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z747 79),(R Z4662 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1790 u39 39),(R Z5430 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2751 117),(R Z6250 u92 92),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3644,(R (R Z7135 u74 74) u94 94),Z3644,Z3644⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5094 u91 91) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2045,(R Z5563 u109 109),Z2045,Z2045⟩,⟨(R u57 Z2921 57),(R Z6490 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3868,(R Z7409 u80 80),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4130 u91 91),(R (R Z7438 u80 80) u92 92),(R u1 Z14 1)⟩,⟨(R u53 Z1038 53),(R Z5135 u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z5584 u126 126),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u121 Z2944 121),(R Z6561 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4303 u26 26),(R (R Z7651 u64 64) u94 94),(R u1 Z180 1)⟩,⟨Z1182,Z5232,Z1182,Z1182⟩,⟨(R u79 Z2446 79),(R Z5828 u109 109),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R Z3234 u64 64),Z6799,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R Z4499 u102 102),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R Z1497 u94 94),(R (R Z5362 u26 26) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2693,Z6034,Z2693,Z2693⟩,⟨Z3479,(R (R Z7042 u74 74) u92 92),Z3479,Z3479⟩⟩,⟨⟨(R u65 Z840 65),Z4700,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),(R (R Z5483 u91 91) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2810 53),(R Z6314 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3735,(R Z7190 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4179,(R (R Z7467 u64 64) u80 80),(R u65 Z33 65)⟩,⟨Z1087,(R Z5173 u112 112),Z1087,Z1087⟩,⟨Z2213,(R (R Z5689 u102 102) u112 112),Z2213,Z2213⟩,⟨(R u57 Z3003 57),Z6630,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4346 u91 91),(R Z7724 u92 92),(R Z250 u14 14)⟩,⟨Z1218,(R Z5287 u109 109),Z1218,Z1218⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5844 u112 112),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3317,(R Z6882 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z560 4),Z4606,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R Z5399 u26 26) u112 112),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2716,(R Z6122 u74 74),Z2716,Z2716⟩,⟨Z3546,(R (R Z7075 u74 74) u80 80),Z3546,Z3546⟩⟩,⟨⟨Z899,Z4727,Z899,Z899⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5500 u91 91),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R Z2880 u64 64),Z6370,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3787,Z7235,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4220,(R Z7516 u92 92),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1125,Z5189,Z1125,Z1125⟩,⟨Z2242,(R (R Z5707 u102 102) u126 126),Z2242,Z2242⟩,⟨(R Z3073 u64 64),(R Z6708 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4390 u109 109),(R Z7781 u64 64),(R u4 Z335 4)⟩,⟨(R (R (R Z1335 u74 74) u92 92) u94 94),(R Z5308 u126 126),(R (R (R Z1335 u74 74) u92 92) u94 94),(R (R (R Z1335 u74 74) u92 92) u94 94)⟩,⟨Z2611,(R Z5860 u126 126),Z2611,Z2611⟩,⟨Z3359,Z6911,Z3359,Z3359⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4638 u109 109),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1724,(R (R Z5415 u26 26) u126 126),Z1724,Z1724⟩,⟨(R u117 Z2738 117),Z6202,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3598,(R Z7112 u74 74),Z3598,Z3598⟩⟩,⟨⟨Z935,(R (R Z5076 u26 26) u102 102),Z935,Z935⟩,⟨(R u103 Z2016 103),(R (R Z5530 u102 102) u126 126),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2905,Z6442,Z2905,Z2905⟩,⟨Z3833,Z7284,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4259 u26 26),(R Z7592 u94 94),(R u68 Z161 68)⟩,⟨Z1155,(R (R Z5210 u91 91) u102 102),Z1155,Z1155⟩,⟨(R Z2293 u112 112),Z5811,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6749 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4413 u126 126),Z7835,(R Z384 u80 80)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5331 u26 26),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2668,(R Z5958 u74 74),Z2668,Z2668⟩,⟨Z3418,Z6976,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4668 u112 112) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u103 Z1802 103),(R (R Z5448 u91 91) u102 102),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2755 53),Z6266,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3671,(R (R Z7144 u64 64) u74 74),Z3671,Z3671⟩⟩,⟨⟨(R u4 Z982 4),(R Z5098 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2052 u39 39),(R Z5567 u112 112),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2928 57),(R Z6502 u92 92),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3876,(R Z7414 u80 80),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4144 u102 102),(R (R (R Z7443 u64 64) u80 80) u92 92),(R u65 Z21 65)⟩,⟨(R u117 Z1058 117),(R Z5158 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u110 (R u106 Z2174 106) 110),(R Z5676 u102 102),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u57 Z2948 57),Z6578,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4308 u26 26) u126 126),(R Z7677 u64 64),(R u65 Z202 65)⟩,⟨Z1192,(R (R Z5250 u102 102) u109 109),Z1192,Z1192⟩,⟨Z2463,(R Z5832 u109 109),Z2463,Z2463⟩,⟨Z3245,Z6816,Z3245,Z3245⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4505 u102 102) u126 126),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),(R Z5386 u26 26),(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨Z2700,Z6054,Z2700,Z2700⟩,⟨Z3493,(R Z7051 u74 74),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z851 65),Z4706,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1857 68),(R (R Z5487 u91 91) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2833 117),(R Z6330 u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3750,(R Z7197 u80 80),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4184 u126 126),(R (R Z7473 u64 64) u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1094,(R Z5177 u112 112),Z1094,Z1094⟩,⟨Z2222,(R Z5694 u102 102),Z2222,Z2222⟩,⟨(R u57 Z3013 57),(R Z6652 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4358 u91 91),(R Z7735 u94 94),(R u78 Z268 78)⟩,⟨(R u96 Z1226 96),(R Z5291 u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2576,(R (R Z5848 u112 112) u126 126),Z2576,Z2576⟩,⟨Z3325,(R (R Z6886 u74 74) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u4 Z566 4),(R Z4614 u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1641 96),(R Z5403 u26 26),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u53 Z2722 53),(R Z6138 u74 74),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3575,(R (R Z7080 u74 74) u80 80),Z3575,Z3575⟩⟩,⟨⟨Z908,(R Z4731 u126 126),Z908,Z908⟩,⟨(R Z1946 u46 46),(R (R Z5504 u91 91) u126 126),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2892,Z6394,Z2892,Z2892⟩,⟨Z3801,(R Z7252 u94 94),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4230,(R (R Z7530 u64 64) u94 94),(R u4 Z144 4)⟩,⟨Z1129,(R (R Z5193 u26 26) u91 91),Z1129,Z1129⟩,⟨Z2259,(R Z5795 u109 109),Z2259,Z2259⟩,⟨Z3084,Z6719,Z3084,Z3084⟩⟩,⟨⟨(R u4 Z345 4),Z4398,(R Z7786 u64 64),(R u4 Z345 4)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5312 u126 126),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2635,(R Z5864 u126 126),Z2635,Z2635⟩,⟨Z3376,(R Z6934 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4643 u109 109) u126 126),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u106 Z1740 106),(R Z5422 u91 91),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2742 117),Z6222,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3613,(R (R Z7117 u64 64) u74 74),Z3613,Z3613⟩⟩,⟨⟨Z947,(R Z5083 u26 26),Z947,Z947⟩,⟨(R u103 Z2025 103),Z5554,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2909,(R Z6453 u94 94),Z2909,Z2909⟩,⟨Z3840,(R (R Z7306 u64 64) u80 80),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4268 u26 26) u102 102),Z7602,(R u68 Z165 68)⟩,⟨Z1162,(R Z5217 u91 91),Z1162,Z1162⟩,⟨(R Z2318 u46 46),Z5815,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6761,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4420,Z7846,(R u1 Z398 1)⟩,⟨Z1447,(R Z5336 u26 26),Z1447,Z1447⟩,⟨Z2673,Z5978,Z2673,Z2673⟩,⟨Z3425,(R (R Z6991 u64 64) u92 92),Z3425,Z3425⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4678,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨Z1815,(R (R (R Z5452 u91 91) u102 102) u126 126),Z1815,Z1815⟩,⟨(R u53 Z2759 53),Z6286,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3692,(R (R Z7151 u64 64) u74 74),Z3692,Z3692⟩⟩,⟨⟨(R u4 Z989 4),(R Z5103 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2066 103),(R Z5571 u112 112),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 Z2932 121),(R Z6526 u92 92),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3880,(R Z7418 u80 80),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R Z7426 u80 80),(R u1 Z7 1)⟩,⟨(R u68 Z1008 68),Z5114,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2102 57),Z5577,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2937 121),(R Z6538 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4290 u26 26),(R Z7622 u64 64),(R u68 Z170 68)⟩,⟨Z1174,(R Z5223 u102 102),Z1174,Z1174⟩,⟨Z2402,(R (R (R Z5821 u109 109) u112 112) u126 126),Z2402,Z2402⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6781 u80 80),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4488 u102 102) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1469,(R (R (R Z5355 u26 26) u102 102) u109 109),Z1469,Z1469⟩,⟨Z2679,Z5998,Z2679,Z2679⟩,⟨Z3445,(R Z7021 u64 64),Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4685 u126 126),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u4 Z1828 4),(R Z5476 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2780 117),(R Z6301 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3719,(R Z7161 u74 74),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4167,(R Z7455 u80 80),(R u65 Z26 65)⟩,⟨(R u117 Z1067 117),(R Z5166 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2194,(R (R Z5681 u102 102) u109 109),Z2194,Z2194⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6602,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4333 u91 91),(R Z7699 u92 92),(R u65 Z213 65)⟩,⟨(R Z1208 u32 32),(R Z5277 u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5837 u109 109) u126 126),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3261,(R (R Z6838 u64 64) u92 92),Z3261,Z3261⟩⟩,⟨⟨(R Z543 u91 91),(R Z4590 u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1568,(R (R Z5392 u26 26) u109 109),Z1568,Z1568⟩,⟨Z2706,Z6078,Z2706,Z2706⟩,⟨Z3505,(R (R Z7067 u64 64) u74 74),Z3505,Z3505⟩⟩,⟨⟨(R Z885 u26 26),(R Z4714 u126 126),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1864 68),(R (R Z5493 u91 91) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z6348 u64 64) u80 80),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,⟨Z3762,Z7212,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4196 u91 91),(R (R Z7482 u64 64) u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1108,Z5182,Z1108,Z1108⟩,⟨Z2235,(R (R Z5700 u102 102) u126 126),Z2235,Z2235⟩,⟨(R u121 Z3028 121),(R Z6670 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z4364 u91 91) u126 126),(R Z7754 u94 94),(R (R Z306 u15 15) u39 39)⟩,⟨(R u57 Z1250 57),(R Z5297 u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2598,Z5853,Z2598,Z2598⟩,⟨Z3339,(R Z6893 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z619,(R (R Z4622 u109 109) u112 112),Z619,Z619⟩,⟨Z1659,(R Z5408 u26 26),Z1659,Z1659⟩,⟨(R u53 Z2728 53),(R Z6162 u74 74),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3585,(R (R Z7094 u64 64) u74 74),Z3585,Z3585⟩⟩,⟨⟨Z916,(R Z5061 u102 102),Z916,Z916⟩,⟨(R u103 Z2005 103),(R Z5523 u102 102),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2898,(R Z6409 u94 94),Z2898,Z2898⟩,⟨Z3809,(R Z7264 u64 64),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4245 u126 126),(R Z7565 u64 64),(R u4 Z153 4)⟩,⟨Z1141,(R (R Z5201 u26 26) u112 112),Z1141,Z1141⟩,⟨(R u106 Z2270 106),(R Z5801 u112 112),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3099,(R Z6734 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R u4 Z353 4),Z4404,Z7801,(R u4 Z353 4)⟩,⟨Z1353,(R (R Z5321 u26 26) u91 91),Z1353,Z1353⟩,⟨Z2660,(R Z5869 u126 126),Z2660,Z2660⟩,⟨Z3385,(R Z6941 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u79 Z744 79),(R Z4656 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1787 u39 39),(R Z5427 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2748 117),Z6238,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3637,(R (R (R Z7127 u64 64) u74 74) u92 92),Z3637,Z3637⟩⟩,⟨⟨(R Z968 u91 91),(R Z5088 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2030,(R (R Z5559 u109 109) u112 112),Z2030,Z2030⟩,⟨(R u57 Z2917 57),Z6474,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3861,(R Z7387 u64 64),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3970,(R Z7432 u80 80),(R u1 Z11 1)⟩,⟨(R u53 Z1027 53),(R Z5132 u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5581,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2941 121),(R Z6548 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4298 u26 26),(R Z7640 u92 92),(R u68 Z174 68)⟩,⟨Z1179,Z5229,Z1179,Z1179⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z5825 u109 109),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3231,(R Z6791 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4494 u102 102),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1473,(R (R Z5359 u26 26) u102 102),Z1473,Z1473⟩,⟨Z2684,Z6018,Z2684,Z2684⟩,⟨Z3471,(R Z7036 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z811,Z4692,Z811,Z811⟩,⟨(R u4 Z1836 4),(R Z5480 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2806,(R (R Z6309 u80 80) u94 94),Z2806,Z2806⟩,⟨Z3729,(R (R Z7172 u64 64) u74 74),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4175,(R Z7461 u80 80),(R u65 Z30 65)⟩,⟨Z1081,(R (R Z5170 u109 109) u126 126),Z1081,Z1081⟩,⟨Z2207,(R (R (R Z5685 u102 102) u109 109) u126 126),Z2207,Z2207⟩,⟨(R u57 Z3000 57),Z6622,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z225,(R (R Z4340 u91 91) u109 109),(R Z7720 u92 92),Z225⟩,⟨Z1215,Z5284,Z1215,Z1215⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5841 u112 112) u126 126),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u96 Z3299 96),Z6872,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u4 Z554 4),Z4598,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1583 96),(R (R Z5396 u26 26) u109 109),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2713,(R (R Z6110 u74 74) u80 80),Z2713,Z2713⟩,⟨Z3539,(R (R (R Z7072 u74 74) u80 80) u94 94),Z3539,Z3539⟩⟩,⟨⟨(R Z890 u26 26),(R Z4722 u126 126),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u53 Z1881 53),(R (R Z5497 u91 91) u126 126),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6361 u94 94),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,⟨Z3780,Z7224,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4217,(R Z7501 u92 92),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1121,Z5186,Z1121,Z1121⟩,⟨Z2239,(R Z5704 u102 102),Z2239,Z2239⟩,⟨Z3052,(R Z6688 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),(R Z4376 u102 102),(R (R Z7762 u64 64) u94 94),(R u103 (R u79 Z322 79) 103)⟩,⟨(R u121 Z1279 121),(R Z5305 u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2607,Z5857,Z2607,Z2607⟩,⟨Z3353,(R Z6902 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4632 u109 109),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u65 Z1700 65),(R Z5412 u26 26),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2735 53),Z6186,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3593,(R (R Z7106 u64 64) u74 74),Z3593,Z3593⟩⟩,⟨⟨Z926,Z5072,Z926,Z926⟩,⟨(R u103 Z2010 103),(R Z5527 u102 102),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2902,Z6422,Z2902,Z2902⟩,⟨Z3828,Z7280,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4252,Z7576,(R u4 Z158 4)⟩,⟨Z1152,(R Z5205 u26 26),Z1152,Z1152⟩,⟨Z2278,Z5807,Z2278,Z2278⟩,⟨(R Z3103 u92 92),(R Z6742 u74 74),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u68 Z372 68),Z4410,Z7821,(R u68 Z372 68)⟩,⟨Z1367,(R (R (R Z5325 u26 26) u91 91) u126 126),Z1367,Z1367⟩,⟨Z2665,(R Z5914 u94 94),Z2665,Z2665⟩,⟨Z3413,(R Z6958 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z748 79),(R Z4664 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u103 Z1796 103),(R (R Z5445 u91 91) u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 Z2752 117),(R Z6253 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3647,(R (R (R Z7136 u64 64) u74 74) u94 94),Z3647,Z3647⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5095 u91 91) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2046,(R (R Z5564 u109 109) u126 126),Z2046,Z2046⟩,⟨(R u57 Z2922 57),(R Z6492 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3873,(R (R Z7410 u64 64) u80 80),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4141 u102 102),(R (R Z7439 u80 80) u92 92),(R u1 Z15 1)⟩,⟨(R u53 Z1039 53),(R (R Z5136 u102 102) u126 126),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u106 Z2164 106),Z5585,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2945 121),(R Z6562 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4305 u26 26) u126 126),Z7657,(R u1 Z186 1)⟩,⟨Z1183,(R Z5233 u126 126),Z1183,Z1183⟩,⟨(R u103 (R u79 Z2447 79) 103),(R Z5829 u109 109),(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨(R Z3235 u64 64),Z6800,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z493,(R Z4500 u102 102),Z493,Z493⟩,⟨(R Z1498 u94 94),(R (R Z5382 u26 26) u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2694,(R Z6042 u80 80),Z2694,Z2694⟩,⟨Z3481,(R Z7046 u74 74),Z3481,Z3481⟩⟩,⟨⟨(R u65 Z843 65),(R Z4702 u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1851 68),(R (R Z5484 u91 91) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2817 53),(R Z6318 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3737,(R (R Z7191 u80 80) u92 92),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4181 u126 126),(R Z7468 u80 80),(R u65 Z34 65)⟩,⟨Z1088,(R Z5174 u112 112),Z1088,Z1088⟩,⟨Z2215,(R (R Z5690 u102 102) u112 112),Z2215,Z2215⟩,⟨(R u57 Z3010 57),Z6634,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z251,(R Z4354 u91 91),(R (R Z7726 u64 64) u92 92),Z251⟩,⟨(R u96 Z1219 96),(R Z5288 u109 109),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5845 u112 112) u126 126),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3319,(R Z6883 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z561 4),Z4607,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u79 Z1593 79),(R (R Z5400 u26 26) u112 112),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2717,(R (R Z6126 u74 74) u92 92),Z2717,Z2717⟩,⟨Z3547,(R (R Z7076 u74 74) u80 80),Z3547,Z3547⟩⟩,⟨⟨Z901,Z4728,Z901,Z901⟩,⟨Z1931,(R (R Z5501 u91 91) u126 126),Z1931,Z1931⟩,⟨(R Z2881 u64 64),Z6374,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3789,(R Z7242 u92 92),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4224 u109 109),(R Z7520 u92 92),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1126 u94 94),(R Z5190 u126 126),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2247,(R Z5790 u109 109),Z2247,Z2247⟩,⟨(R Z3074 u64 64),(R Z6710 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4392 u109 109),Z7782,(R u4 Z339 4)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5309,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2613,Z5861,Z2613,Z2613⟩,⟨Z3372,Z6914,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z631 78),(R Z4640 u109 109),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1734 u42 42),(R Z5416 u26 26),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2739 117),Z6206,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3599,(R Z7113 u74 74),Z3599,Z3599⟩⟩,⟨⟨Z938,(R (R Z5080 u26 26) u109 109),Z938,Z938⟩,⟨(R u103 Z2021 103),(R Z5531 u102 102),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2906,(R Z6446 u64 64),Z2906,Z2906⟩,⟨Z3835,Z7290,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4265 u26 26) u102 102),(R (R Z7596 u64 64) u94 94),(R u68 Z162 68)⟩,⟨Z1156,(R Z5213 u91 91),Z1156,Z1156⟩,⟨Z2308,(R Z5812 u126 126),Z2308,Z2308⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6750,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z387,(R Z4414 u126 126),(R Z7836 u64 64),Z387⟩,⟨(R Z1418 u26 26),(R (R Z5332 u26 26) u109 109),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2669,Z5962,Z2669,Z2669⟩,⟨Z3420,Z6977,Z3420,Z3420⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z4672 u112 112),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u103 Z1803 103),(R (R Z5449 u91 91) u102 102),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2756 53),Z6270,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3675,(R Z7146 u74 74),Z3675,Z3675⟩⟩,⟨⟨(R u4 Z984 4),(R Z5099 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2053 u39 39),(R Z5568 u112 112),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2929 57),(R Z6506 u92 92),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3877,(R Z7415 u80 80),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4154,(R (R Z7447 u80 80) u94 94),(R u65 Z22 65)⟩,⟨(R u117 Z1059 117),Z5159,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u106 Z2176 106),(R Z5677 u102 102),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2951 57),Z6582,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4310 u26 26),Z7679,(R u65 Z206 65)⟩,⟨Z1195,(R (R Z5251 u102 102) u112 112),Z1195,Z1195⟩,⟨Z2472,(R (R Z5833 u109 109) u126 126),Z2472,Z2472⟩,⟨Z3247,(R Z6817 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z517,(R (R Z4506 u102 102) u126 126),Z517,Z517⟩,⟨(R (R (R Z1526 u14 14) u26 26) u32 32),(R Z5387 u26 26),(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R (R Z1526 u14 14) u26 26) u32 32)⟩,⟨Z2701,(R Z6058 u92 92),Z2701,Z2701⟩,⟨Z3495,(R (R Z7052 u64 64) u74 74),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z854 65),Z4707,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1859 68),(R (R Z5488 u91 91) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2834 117),(R Z6338 u80 80),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3756,(R Z7199 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4186,(R Z7474 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1098,Z5178,Z1098,Z1098⟩,⟨Z2224,(R Z5695 u102 102),Z2224,Z2224⟩,⟨(R u57 Z3014 57),Z6654,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z277 u102 102),(R Z4359 u91 91),(R Z7739 u94 94),(R Z277 u102 102)⟩,⟨(R u96 Z1228 96),(R Z5292 u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2580,(R Z5849 u112 112),Z2580,Z2580⟩,⟨Z3327,(R Z6889 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z581 68),(R Z4616 u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R Z5404 u26 26),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,⟨(R u53 Z2724 53),(R Z6142 u74 74),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3579,(R (R (R Z7081 u64 64) u74 74) u80 80),Z3579,Z3579⟩⟩,⟨⟨Z911,(R Z4732 u126 126),Z911,Z911⟩,⟨(R Z1948 u46 46),(R Z5505 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2893,(R Z6398 u64 64),Z2893,Z2893⟩,⟨Z3803,(R Z7254 u94 94),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4238,Z7540,(R u4 Z145 4)⟩,⟨Z1131,(R Z5194 u26 26),Z1131,Z1131⟩,⟨Z2261,(R Z5796 u112 112),Z2261,Z2261⟩,⟨Z3086,Z6725,Z3086,Z3086⟩⟩,⟨⟨(R u4 Z346 4),Z4400,Z7788,(R u4 Z346 4)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u94 94),(R (R Z5313 u26 26) u91 91),(R (R (R Z1340 u74 74) u92 92) u94 94),(R (R (R Z1340 u74 74) u92 92) u94 94)⟩,⟨Z2639,Z5865,Z2639,Z2639⟩,⟨Z3378,(R (R Z6935 u80 80) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z4644 u109 109) u126 126),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u106 Z1746 106),(R (R Z5423 u91 91) u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2743 117),Z6224,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3620,(R (R Z7120 u74 74) u92 92),Z3620,Z3620⟩⟩,⟨⟨Z956,(R Z5084 u26 26),Z956,Z956⟩,⟨(R u103 Z2026 103),Z5555,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2910,(R Z6454 u94 94),Z2910,Z2910⟩,⟨Z3854,(R Z7319 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4281 u26 26) u109 109),(R Z7604 u64 64),(R u68 Z166 68)⟩,⟨Z1163,(R Z5218 u91 91),Z1163,Z1163⟩,⟨(R Z2319 u46 46),(R Z5816 u126 126),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6763 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4478 u102 102),(R Z7847 u64 64),(R u1 Z401 1)⟩,⟨Z1450,(R Z5337 u26 26),Z1450,Z1450⟩,⟨Z2674,Z5982,Z2674,Z2674⟩,⟨Z3427,(R Z6996 u94 94),Z3427,Z3427⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4679,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨Z1818,(R (R Z5453 u91 91) u102 102),Z1818,Z1818⟩,⟨(R u53 Z2760 53),(R Z6292 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3696,(R Z7153 u74 74),Z3696,Z3696⟩⟩,⟨⟨(R u4 Z990 4),(R Z5108 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z2082 u102 102) u112 112),Z5572,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u121 Z2933 121),(R (R Z6532 u64 64) u92 92),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3881,(R Z7420 u80 80),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3886,(R Z7428 u80 80),(R u1 Z8 1)⟩,⟨(R u68 Z1012 68),(R Z5129 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2105 u42 42),Z5578,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u121 Z2938 121),(R Z6541 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4291 u26 26),(R Z7631 u64 64),(R u68 Z171 68)⟩,⟨Z1176,Z5226,Z1176,Z1176⟩,⟨Z2404,(R (R Z5822 u109 109) u112 112),Z2404,Z2404⟩,⟨(R Z3183 u46 46),(R (R Z6782 u80 80) u92 92),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4490 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1470,(R (R (R Z5356 u26 26) u102 102) u112 112),Z1470,Z1470⟩,⟨Z2680,Z6002,Z2680,Z2680⟩,⟨Z3446,(R Z7026 u64 64),Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z4686 u126 126),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u4 Z1831 4),(R Z5477 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2783 117),(R Z6302 u80 80),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3725,(R (R Z7162 u64 64) u74 74),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4170,(R Z7456 u80 80),(R u65 Z27 65)⟩,⟨(R u117 Z1069 117),(R Z5167 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2196,(R (R Z5682 u102 102) u109 109),Z2196,Z2196⟩,⟨(R u121 Z2981 121),Z6606,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4334 u91 91),(R Z7706 u92 92),(R u65 Z214 65)⟩,⟨(R u96 Z1210 96),Z5281,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2507,(R Z5838 u112 112),Z2507,Z2507⟩,⟨Z3263,(R Z6839 u94 94),Z3263,Z3263⟩⟩,⟨⟨Z546,(R Z4592 u109 109),Z546,Z546⟩,⟨Z1571,(R (R Z5393 u26 26) u109 109),Z1571,Z1571⟩,⟨Z2707,Z6094,Z2707,Z2707⟩,⟨Z3527,(R (R Z7069 u74 74) u80 80),Z3527,Z3527⟩⟩,⟨⟨Z887,(R Z4716 u126 126),Z887,Z887⟩,⟨Z1871,(R Z5494 u91 91),Z1871,Z1871⟩,⟨(R u117 Z2845 117),Z6350,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3763,(R Z7214 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,Z4200,(R (R Z7487 u64 64) u80 80),Z88⟩,⟨Z1114,Z5183,Z1114,Z1114⟩,⟨Z2236,(R Z5701 u102 102),Z2236,Z2236⟩,⟨(R u121 Z3036 121),(R Z6672 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),(R Z4366 u91 91),(R Z7756 u94 94),(R (R Z307 u15 15) u39 39)⟩,⟨(R u121 Z1268 121),(R Z5301 u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2599,Z5854,Z2599,Z2599⟩,⟨Z3341,(R Z6895 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4624 u109 109) u112 112),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u1 Z1663 1),(R Z5409 u26 26),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2729 53),(R (R Z6168 u64 64) u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3586,(R (R Z7096 u74 74) u92 92),Z3586,Z3586⟩⟩,⟨⟨Z917,(R Z5065 u109 109),Z917,Z917⟩,⟨(R u103 Z2007 103),(R (R Z5524 u102 102) u109 109),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2899,(R Z6410 u94 94),Z2899,Z2899⟩,⟨Z3823,Z7269,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4246 u126 126),(R Z7567 u92 92),(R u4 Z154 4)⟩,⟨Z1146,(R Z5202 u26 26),Z1146,Z1146⟩,⟨(R u106 Z2271 106),Z5802,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3100 u92 92),(R Z6736 u74 74),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u68 Z361 68),Z4406,Z7806,(R u68 Z361 68)⟩,⟨Z1358,(R (R Z5322 u26 26) u91 91),Z1358,Z1358⟩,⟨Z2661,Z5870,Z2661,Z2661⟩,⟨Z3386,(R Z6943 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u79 Z745 79),(R Z4658 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1788 u39 39),(R Z5428 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2749 117),Z6242,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3641,(R (R Z7131 u74 74) u94 94),Z3641,Z3641⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z5090 u91 91) u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2041,(R Z5561 u109 109),Z2041,Z2041⟩,⟨(R u57 Z2918 57),Z6482,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3862,(R (R Z7400 u80 80) u92 92),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4126 u26 26),(R (R Z7433 u64 64) u80 80),(R u1 Z12 1)⟩,⟨(R u53 Z1032 53),(R Z5133 u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2123 121),(R Z5582 u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2942 121),(R Z6549 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z175,(R Z4300 u26 26),(R Z7641 u92 92),Z175⟩,⟨Z1180,Z5230,Z1180,Z1180⟩,⟨(R u103 Z2444 103),(R (R Z5826 u109 109) u126 126),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R Z3232 u64 64),(R (R Z6792 u64 64) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4496 u102 102),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1495 u94 94),(R (R Z5360 u26 26) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2690,Z6022,Z2690,Z2690⟩,⟨Z3472,(R (R Z7038 u74 74) u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z814 1),Z4696,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2807 53),(R (R Z6310 u80 80) u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3732,Z7186,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4176,(R Z7462 u80 80),(R u65 Z31 65)⟩,⟨Z1082,(R Z5171 u109 109),Z1082,Z1082⟩,⟨Z2210,(R (R Z5686 u102 102) u109 109),Z2210,Z2210⟩,⟨(R u57 Z3001 57),(R Z6626 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z228,(R (R Z4342 u91 91) u112 112),(R Z7721 u92 92),Z228⟩,⟨(R u96 Z1216 96),(R (R Z5285 u109 109) u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5842 u112 112),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u96 Z3308 96),(R Z6873 u64 64),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R u4 Z555 4),Z4600,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z5397 u26 26) u112 112),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2714,(R Z6114 u74 74),Z2714,Z2714⟩,⟨Z3540,(R (R Z7073 u74 74) u80 80),Z3540,Z3540⟩⟩,⟨⟨Z895,(R Z4724 u126 126),Z895,Z895⟩,⟨(R u53 Z1888 53),(R Z5498 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2859,(R Z6362 u94 94),Z2859,Z2859⟩,⟨Z3784,(R Z7226 u64 64),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4218,Z7509,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1123 u94 94),Z5187,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2240,(R (R Z5705 u102 102) u126 126),Z2240,Z2240⟩,⟨Z3068,Z6702,Z3068,Z3068⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z4386,(R (R Z7767 u64 64) u94 94),(R u103 (R u79 Z327 79) 103)⟩,⟨(R u121 Z1280 121),Z5306,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2608,(R Z5858 u126 126),Z2608,Z2608⟩,⟨Z3355,Z6905,Z3355,Z3355⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4634 u109 109),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1706,(R (R Z5413 u26 26) u126 126),Z1706,Z1706⟩,⟨(R u53 Z2736 53),(R Z6190 u92 92),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3594,(R (R Z7107 u74 74) u92 92),Z3594,Z3594⟩⟩,⟨⟨Z928,(R (R Z5073 u26 26) u91 91),Z928,Z928⟩,⟨(R u103 Z2012 103),(R Z5528 u102 102),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2903,Z6426,Z2903,Z2903⟩,⟨Z3829,Z7281,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4254 u26 26) u91 91),(R Z7582 u92 92),(R u68 Z159 68)⟩,⟨Z1153,(R (R Z5206 u26 26) u126 126),Z1153,Z1153⟩,⟨(R u106 Z2282 106),Z5808,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3104 u92 92),(R Z6746 u74 74),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u68 Z373 68),Z4411,(R Z7822 u64 64),(R u68 Z373 68)⟩,⟨Z1403,(R (R Z5326 u26 26) u91 91),Z1403,Z1403⟩,⟨Z2666,Z5947,Z2666,Z2666⟩,⟨Z3415,Z6964,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4665 u112 112) u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u103 Z1797 103),(R (R (R Z5446 u91 91) u102 102) u109 109),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2753,Z6258,Z2753,Z2753⟩,⟨Z3649,(R Z7139 u74 74),Z3649,Z3649⟩⟩,⟨⟨(R u4 Z978 4),(R Z5096 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2047,(R Z5565 u109 109),Z2047,Z2047⟩,⟨(R u57 Z2926 57),(R (R Z6493 u92 92) u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3874,(R Z7411 u80 80),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4142 u102 102),(R (R Z7441 u80 80) u92 92),(R u1 Z17 1)⟩,⟨(R u117 Z1053 117),(R Z5137 u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z5586 u126 126),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z2946,(R (R Z6565 u64 64) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4306 u26 26) u126 126),Z7667,(R u1 Z192 1)⟩,⟨Z1185,Z5234,Z1185,Z1185⟩,⟨Z2459,(R (R Z5830 u109 109) u126 126),Z2459,Z2459⟩,⟨Z3237,Z6803,Z3237,Z3237⟩⟩,⟨⟨Z503,(R Z4502 u102 102),Z503,Z503⟩,⟨Z1499,(R (R Z5383 u26 26) u112 112),Z1499,Z1499⟩,⟨Z2697,Z6046,Z2697,Z2697⟩,⟨Z3489,(R Z7047 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z845 65),(R Z4704 u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),(R (R Z5485 u91 91) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2819 53),(R Z6322 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3738,(R Z7194 u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z35,(R Z4182 u126 126),(R Z7469 u80 80),Z35⟩,⟨Z1090,(R Z5175 u112 112),Z1090,Z1090⟩,⟨Z2220,(R (R (R Z5691 u102 102) u112 112) u126 126),Z2220,Z2220⟩,⟨(R u57 Z3011 57),Z6642,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4355 u91 91),(R (R Z7731 u64 64) u92 92),(R Z254 u14 14)⟩,⟨(R u96 Z1222 96),(R Z5289 u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5846 u112 112),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3321,(R Z6884 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z563 4),Z4608,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u79 Z1595 79),(R (R (R Z5401 u26 26) u112 112) u126 126),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2718,(R (R Z6129 u74 74) u94 94),Z2718,Z2718⟩,⟨Z3548,(R (R Z7077 u74 74) u80 80),Z3548,Z3548⟩⟩,⟨⟨Z903,(R Z4729 u126 126),Z903,Z903⟩,⟨Z1937,(R Z5502 u91 91),Z1937,Z1937⟩,⟨(R Z2883 u64 64),Z6378,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3792,(R Z7243 u92 92),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4226 u112 112),(R (R Z7521 u64 64) u92 92),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1127 u94 94),Z5191,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2248,(R Z5792 u109 109),Z2248,Z2248⟩,⟨(R Z3075 u64 64),(R Z6713 u74 74),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4394 u112 112),Z7784,(R u4 Z340 4)⟩,⟨(R (R (R Z1337 u74 74) u92 92) u94 94),(R Z5310 u126 126),(R (R (R Z1337 u74 74) u92 92) u94 94),(R (R (R Z1337 u74 74) u92 92) u94 94)⟩,⟨Z2623,(R Z5862 u126 126),Z2623,Z2623⟩,⟨Z3373,(R Z6916 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4641 u109 109) u126 126),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1736 u42 42),(R (R Z5417 u26 26) u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2740 117),Z6210,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3601,(R Z7115 u74 74),Z3601,Z3601⟩⟩,⟨⟨Z940,(R (R Z5081 u26 26) u112 112),Z940,Z940⟩,⟨(R u103 Z2022 103),(R Z5551 u109 109),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2907,(R Z6448 u64 64),Z2907,Z2907⟩,⟨Z3837,(R Z7292 u64 64),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4266 u26 26) u102 102),Z7599,(R u68 Z163 68)⟩,⟨Z1160,(R (R Z5214 u91 91) u109 109),Z1160,Z1160⟩,⟨Z2313,Z5813,Z2313,Z2313⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6753 u92 92),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4415 u126 126),(R Z7841 u64 64),(R u1 Z389 1)⟩,⟨(R Z1419 u32 32),(R (R Z5333 u26 26) u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2671,(R Z5970 u80 80),Z2671,Z2671⟩,⟨Z3422,Z6980,Z3422,Z3422⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4674,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨Z1805,(R (R Z5450 u91 91) u102 102),Z1805,Z1805⟩,⟨(R u53 Z2757 53),Z6274,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3677,(R Z7147 u74 74),Z3677,Z3677⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5100 u91 91) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2055 u39 39),(R Z5569 u112 112),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2930 121),(R Z6510 u92 92),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3878,(R Z7416 u80 80),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4158 u109 109),(R (R Z7448 u80 80) u94 94),(R u65 Z23 65)⟩,⟨(R u117 Z1062 117),Z5162,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u106 (R Z2186 u74 74) 106),(R (R Z5678 u102 102) u126 126),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u121 Z2974 121),Z6594,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4312 u26 26),(R Z7681 u64 64),(R u65 Z207 65)⟩,⟨Z1198,(R Z5254 u102 102),Z1198,Z1198⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5834 u109 109),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3258,Z6823,Z3258,Z3258⟩⟩,⟨⟨(R u79 Z520 79),(R (R Z4508 u102 102) u126 126),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1553,(R Z5389 u26 26),Z1553,Z1553⟩,⟨Z2703,(R Z6061 u94 94),Z2703,Z2703⟩,⟨Z3498,(R (R Z7053 u74 74) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z859,Z4708,Z859,Z859⟩,⟨(R u68 Z1860 68),(R (R Z5490 u91 91) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6342 u80 80),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,⟨Z3758,(R Z7200 u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4187,(R Z7477 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1100,Z5179,Z1100,Z1100⟩,⟨Z2225,(R (R Z5696 u102 102) u126 126),Z2225,Z2225⟩,⟨(R u57 Z3015 57),Z6662,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z281,(R Z4360 u91 91),(R (R Z7740 u64 64) u94 94),Z281⟩,⟨Z1231,(R Z5294 u112 112),Z1231,Z1231⟩,⟨Z2581,(R (R Z5850 u112 112) u126 126),Z2581,Z2581⟩,⟨Z3331,(R (R Z6890 u74 74) u92 92),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z595 u74 74) u80 80) u92 92),Z4617,(R (R (R Z595 u74 74) u80 80) u92 92),(R (R (R Z595 u74 74) u80 80) u92 92)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R Z5405 u26 26),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,⟨(R u53 Z2725 53),(R Z6146 u74 74),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3581,(R (R Z7084 u74 74) u92 92),Z3581,Z3581⟩⟩,⟨⟨Z913,(R Z5057 u26 26),Z913,Z913⟩,⟨(R Z1949 u46 46),(R (R Z5506 u91 91) u126 126),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2894,(R Z6400 u64 64),Z2894,Z2894⟩,⟨Z3805,(R (R Z7256 u64 64) u94 94),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4239,(R Z7551 u64 64),(R u4 Z146 4)⟩,⟨Z1134,(R (R Z5196 u26 26) u102 102),Z1134,Z1134⟩,⟨(R Z2264 u42 42),(R Z5798 u112 112),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3090,(R Z6730 u64 64),Z3090,Z3090⟩⟩,⟨⟨(R u4 Z347 4),Z4401,(R Z7790 u64 64),(R u4 Z347 4)⟩,⟨Z1346,(R (R (R Z5315 u26 26) u91 91) u102 102),Z1346,Z1346⟩,⟨Z2646,(R Z5866 u126 126),Z2646,Z2646⟩,⟨Z3380,(R Z6937 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R (R (R u78 (R Z699 u74 74) 78) u80 80) u94 94),(R Z4648 u109 109),(R (R (R u78 (R Z699 u74 74) 78) u80 80) u94 94),(R (R (R u78 (R Z699 u74 74) 78) u80 80) u94 94)⟩,⟨(R u106 Z1752 106),(R (R Z5424 u91 91) u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2744 117),Z6226,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3632,(R (R Z7122 u74 74) u92 92),Z3632,Z3632⟩⟩,⟨⟨(R Z964 u91 91),(R Z5085 u26 26),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z2027 103),Z5556,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2911,Z6462,Z2911,Z2911⟩,⟨Z3858,(R Z7331 u64 64),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4282 u26 26) u109 109),Z7606,(R u68 Z167 68)⟩,⟨Z1164,(R Z5219 u91 91),Z1164,Z1164⟩,⟨(R Z2320 u46 46),(R (R Z5817 u109 109) u112 112),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6778 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4482 u102 102) u109 109),(R Z7852 u64 64),(R u1 Z405 1)⟩,⟨Z1452,(R (R Z5338 u26 26) u126 126),Z1452,Z1452⟩,⟨Z2675,(R Z5986 u92 92),Z2675,Z2675⟩,⟨Z3428,(R (R Z7000 u64 64) u94 94),Z3428,Z3428⟩⟩,⟨⟨(R u79 Z757 79),Z4680,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u4 Z1822 4),(R (R Z5473 u91 91) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2761 53),(R Z6293 u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3706,(R Z7156 u74 74),Z3706,Z3706⟩⟩,⟨⟨(R u68 Z999 68),Z5109,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2083,Z5573,Z2083,Z2083⟩,⟨(R u121 Z2934 121),(R Z6533 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3882,(R Z7421 u80 80),Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27540 ok27540)
