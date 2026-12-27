import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s24162 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138547391594540) (lf 90117) (lf 90117)) (node (lf 12416589993) (lf 125351036895262) (lf 12416589993) (lf 12416589993)) (node (lf 8855446076609906966672) (lf 131955086458956) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16980582645) (lf 7969714093854136991758) (lf 16980582645) (lf 16980582645))) (node (node (lf 1138699) (lf 112155823800325) (lf 1138699) (lf 1138699)) (node (lf 134702591025317) (lf 102260219002924) (lf 134702591025317) (lf 134702591025317)) (node (lf 1117012018962432152) (lf 139654083887216) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3383707) (lf 87970996813846) (lf 3383707) (lf 3383707))) (node (node (lf 14161191059) (lf 1117019160485757030) (lf 14161191059) (lf 14161191059)) (node (lf 918844288368394372) (lf 131953073193006) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563297027211302) (lf 15234973722) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342663) (lf 999913477492047908) (lf 3342663) (lf 3342663))) (node (node (lf 2214830101) (lf 1008919572671741980) (lf 2214830101) (lf 2214830101)) (node (lf 121509793800333) (lf 1026938369496236086) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211023) (lf 7969633027961332547596) (lf 7584211023) (lf 7584211023)) (lf 3375485))) (node (node (node (lf 1335431) (lf 918833288956182580) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 117653516222494) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486509076) (lf 139651802185806) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986667575) (lf 14765113358) (lf 7986667575) (lf 7986667575))) (node (node (lf 80999653353768227677749252) (lf 125351037140997) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 66524279136309) (lf 14362001452) (lf 66524279136309) (lf 66524279136309)) (node (lf 139653010940110) (lf 1022405085738827788) (lf 139653010940110) (lf 139653010940110)) (node (lf 3227925) (lf 118757322850326) (lf 3227925) (lf 3227925))) (node (node (lf 98966046916740) (lf 123151745007644) (lf 98966046916740) (lf 98966046916740)) (node (lf 8486466154191170060422) (lf 9150422829054728552500) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 16845668388) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178841) (lf 101166881374256) (lf 3178841) (lf 3178841))) (node (node (lf 10625756950164884619280) (lf 15435874332) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12322920480632667160590) (lf 7600977394952135344186) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114718383) (lf 84671790792716) (lf 17114718383) (lf 17114718383)) (lf 8925839388))) (node (node (node (lf 1613957) (lf 1116991671687872519) (lf 1613957) (lf 1613957)) (node (lf 16040452239) (lf 16912449566) (lf 16040452239) (lf 16040452239)) (node (lf 122609976533143) (lf 1080990361923141716) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905708437720) (lf 7969714097152671875092) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 927837190347636870) (lf 1035945571099918422) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11585104749883086422042) (lf 1144052852273938476) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709890961569) (lf 15234875406) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195173) (lf 990906277566218266) (lf 3195173) (lf 3195173))) (node (node (lf 5972893719) (lf 136347495268380) (lf 5972893719) (lf 5972893719)) (node (lf 14564270279) (lf 9371909858729212428340) (lf 14564270279) (lf 14564270279)) (node (lf 2056429) (lf 124806918635576) (lf 2056429) (lf 2056429)) (node (lf 3408231) (lf 936856481612562500) (lf 3408231) (lf 3408231))) (node (node (lf 88255274414891845003001860) (lf 1135039055815114780) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8781587041621250719886) (lf 12482936890) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507124760752) (lf 101164465455116) (lf 132507124760752) (lf 132507124760752)) (lf 136348502523932))) (node (node (node (lf 79791760605869320014184452) (lf 131950455947318) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3691405331) (lf 1080959575597105196) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769417) (lf 125359358771296) (lf 66526963769417) (lf 66526963769417)) (node (lf 139105000128732) (lf 999913476418306068) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10805715085) (lf 16912523388) (lf 10805715085) (lf 10805715085)) (node (lf 2089135) (lf 9150422825756193669166) (lf 2089135) (lf 2089135)) (node (lf 1859747) (lf 1022431474689376278) (lf 1859747) (lf 1859747)) (node (lf 3473719) (lf 101165807632416) (lf 3473719) (lf 3473719))) (node (node (lf 14564139161) (lf 139646432886812) (lf 14564139161) (lf 14564139161)) (node (lf 44535388872717) (lf 9150666023434607001652) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 13959454800) (lf 7584194605) (lf 7584194605)) (node (lf 3441009) (lf 14899937368) (lf 3441009) (lf 3441009))) (node (node (lf 1035923583082487942) (lf 95661135872030) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 101553901350691461164236816) (lf 138550948364346) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056371) (lf 666610817155891214) (lf 2056371) (lf 2056371)) (lf 136348502523934)))) (node (node (node (node (lf 155659) (lf 95661135872005) (lf 155659) (lf 155659)) (node (lf 12550791339) (lf 12482723870) (lf 12550791339) (lf 12550791339)) (node (lf 5704933443) (lf 9371972922318135263308) (lf 5704933443) (lf 5704933443)) (node (lf 16980549813) (lf 6125057700878335901710) (lf 16980549813) (lf 16980549813))) (node (node (lf 5033271307) (lf 1080976069681348684) (lf 5033271307) (lf 5033271307)) (node (lf 9002839869819446395028) (lf 1080966172666970156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 138553499295948) (lf 8486529217773582450784) (lf 138553499295948) (lf 138553499295948)) (node (lf 3260681) (lf 747680008495218710) (lf 3260681) (lf 3260681))) (node (node (lf 12013756563) (lf 1135043454465704056) (lf 12013756563) (lf 12013756563)) (node (lf 1026932878649892996) (lf 9298194936729743179822) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1108016365720846502) (lf 15235022880) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457359) (lf 14899511332) (lf 3457359) (lf 3457359))) (node (node (lf 18144022454287) (lf 123151745450012) (lf 18144022454287) (lf 18144022454287)) (node (lf 8117504253868195217548) (lf 15301640246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927727) (lf 6493920523659648335884) (lf 7449927727) (lf 7449927727)) (lf 3473789))) (node (node (node (lf 1597579) (lf 963869282075574277) (lf 1597579) (lf 1597579)) (node (lf 11142328842871013457934) (lf 136347495596062) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12618104419557713788998) (lf 1135024762163740756) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114783975) (lf 5903633724897170210836) (lf 17114783975) (lf 17114783975))) (node (node (lf 918813498284261508) (lf 126452897726548) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11511025036863824265240) (lf 15435874348) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287299617) (lf 1022431474018287628) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211543) (lf 10067181590) (lf 3211543) (lf 3211543))) (node (node (lf 84022336846697872777953286) (lf 138546786844700) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4899528773) (lf 8412634130898297126964) (lf 4899528773) (lf 4899528773)) (node (lf 108807456308923179341512744) (lf 11140882470) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342681) (lf 114361021104176) (lf 3342681) (lf 3342681))) (node (node (lf 123156108083344) (lf 17046683676) (lf 123156108083344) (lf 123156108083344)) (node (lf 122609573945543) (lf 8855355991966666555450) (lf 122609573945543) (lf 122609573945543)) (node (lf 62129722695761) (lf 720652913172807692) (lf 62129722695761) (lf 62129722695761)) (lf 112159112134684))) (node (node (node (lf 581639) (lf 102263641554998) (lf 581639) (lf 581639)) (node (lf 11215841098488869093392) (lf 1135032458745249822) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571222) (lf 1144046255204073556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905708208312) (lf 90169885884436) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 3288473615) (lf 1135024762163740679) (lf 3288473615) (lf 3288473615)) (node (lf 3959857181) (lf 98967723868206) (lf 3959857181) (lf 3959857181)) (node (lf 8302034753247350751392) (lf 1022407285298987028) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227943) (lf 118757591285786) (lf 3227943) (lf 3227943))) (node (node (lf 3825475609) (lf 918833285130780700) (lf 3825475609) (lf 3825475609)) (node (lf 1663051) (lf 131953475846196) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 124809335308356) (lf 2056431) (lf 2056431)) (node (lf 3178857) (lf 13154189380) (lf 3178857) (lf 3178857))) (node (node (lf 1026919682161262724) (lf 1144052852273938460) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1712209) (lf 1116994970223018042) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 108861046964236) (lf 679987) (lf 679987)) (lf 98964972404766))) (node (node (node (lf 1646727) (lf 138547525812278) (lf 1646727) (lf 1646727)) (node (lf 12550824099) (lf 927840484519739436) (lf 12550824099) (lf 12550824099)) (node (lf 103972048137830297584074776) (lf 139653010145376) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1720444884832141422) (lf 120956212019220) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14027071633) (lf 1080987063388209157) (lf 14027071633) (lf 14027071633)) (node (lf 1450145) (lf 8412634127599762243630) (lf 1450145) (lf 1450145)) (node (lf 107598678076773038304280612) (lf 10067140630) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277113) (lf 118757993938976) (lf 3277113) (lf 3277113))) (node (node (lf 10403070090) (lf 1135009369000722460) (lf 10403070090) (lf 10403070090)) (node (lf 12249124496039062568972) (lf 1135009369000722486) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501005) (lf 124809066119256) (lf 8389501005) (lf 8389501005)) (node (lf 3391859) (lf 1818728) (lf 3391859) (lf 3391859))) (node (node (lf 3288670247) (lf 11677319198) (lf 3288670247) (lf 3288670247)) (node (lf 132506252353743) (lf 8855464078357723643962) (lf 132506252353743) (lf 132506252353743)) (node (lf 9224480056518695862450) (lf 7674521152677973508110) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3624239109)))) (node (node (node (node (lf 548899) (lf 95666572001326) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 1135009369000722462) (lf 26941055131685) (lf 26941055131685)) (node (lf 117661905731730) (lf 13825114190) (lf 117661905731730) (lf 117661905731730)) (node (lf 8121147495) (lf 96766553096206) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476770955) (lf 13825064965) (lf 11476770955) (lf 11476770955)) (node (lf 31339772796951) (lf 927853678659469356) (lf 31339772796951) (lf 31339772796951)) (node (lf 16913244364) (lf 9372026978707803340900) (lf 16913244364) (lf 16913244364)) (node (lf 3244301) (lf 7969822184643240591382) (lf 3244301) (lf 3244301))) (node (node (lf 83417800140907063963435012) (lf 98959536406556) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 56630687948871) (lf 1135006070465806388) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 1022418281489170468) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342673) (lf 101166210285606) (lf 3342673) (lf 3342673))) (node (node (lf 1288046537603203086) (lf 139646433132572) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 8707854109071898083468) (lf 16912449590) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194343) (lf 666609717644263436) (lf 16175194343) (lf 16175194343)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 1008905279020367877) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702699) (lf 1080981565829988382) (lf 11879702699) (lf 11879702699)) (node (lf 12618104419007622332438) (lf 16107044948) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2039929) (lf 82473304375316) (lf 2039929) (lf 2039929))) (node (node (lf 43433863667727) (lf 138547391594580) (lf 43433863667727) (lf 43433863667727)) (node (lf 11511308765289616048152) (lf 17046683692) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1585320401054597152) (lf 16845471756) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408159) (lf 999887088541499418) (lf 3408159) (lf 3408159))) (node (node (lf 83573018345606) (lf 102258474057756) (lf 83573018345606) (lf 83573018345606)) (node (lf 5436416069) (lf 9298086853637220974644) (lf 5436416069) (lf 5436416069)) (node (lf 893027) (lf 124809335144496) (lf 893027) (lf 893027)) (node (lf 3490145) (lf 11812012080) (lf 3490145) (lf 3490145))) (node (node (lf 87650737709102135901454371) (lf 1035953265466703900) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 122609573945487) (lf 927843783457488954) (lf 122609573945487) (lf 122609573945487)) (node (lf 13577312605488510795824) (lf 90169349013516) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1089564))) (node (node (node (lf 1630343) (lf 5637586949) (lf 1630343) (lf 1630343)) (node (lf 16174686383) (lf 1135039055815114782) (lf 16174686383) (lf 16174686383)) (node (lf 1777753) (lf 131955757547606) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 96766955749396) (lf 1007675) (lf 1007675))) (node (node (lf 5435957261) (lf 15435874309) (lf 5435957261) (lf 5435957261)) (node (lf 8389091357) (lf 1135002771930923054) (lf 8389091357) (lf 8389091357)) (node (lf 1013430876934635680) (lf 1022431474555158548) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3440943) (lf 10335617050) (lf 3440943) (lf 3440943))) (node (node (lf 10805780631) (lf 1026919677798285340) (lf 10805780631) (lf 10805780631)) (node (lf 13893214411) (lf 9298167918430513791028) (lf 13893214411) (lf 13893214411)) (node (lf 1859755) (lf 1022435875957178438) (lf 1859755) (lf 1859755)) (node (lf 3359083) (lf 14765572166) (lf 3359083) (lf 3359083))) (node (node (lf 30239724199971) (lf 112155286667294) (lf 30239724199971) (lf 30239724199971)) (node (lf 53331750412305) (lf 9150548933142830039098) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007267) (lf 120955675148300) (lf 2007267) (lf 2007267)) (lf 102258473943045))) (node (node (node (lf 1646725) (lf 1008908577555300357) (lf 1646725) (lf 1646725)) (node (lf 31339638579237) (lf 1080962874132037676) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709622509721) (lf 138553766936676) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783967) (lf 6789095455934860443670) (lf 17114783967) (lf 17114783967))) (node (node (lf 1543675923) (lf 1080989263820882020) (lf 1543675923) (lf 1543675923)) (node (lf 14161584323) (lf 9371873826633658515502) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260036) (lf 1022418280818081818) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473723) (lf 10738270240) (lf 3473723) (lf 3473723))) (node (node (lf 102264984453258) (lf 963882476215304220) (lf 102264984453258) (lf 102264984453258)) (node (lf 112713566560397) (lf 13825065014) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980517101) (lf 15235514472) (lf 16980517101) (lf 16980517101)) (lf 3252619)) (node (node (lf 7046766629) (lf 837768490630152222) (lf 7046766629) (lf 7046766629)) (node (lf 132506252353741) (lf 9298239979323086733370) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121131093) (lf 82472901722126) (lf 8121131093) (lf 8121131093)) (lf 112159112134700)))) (node (node (node (node (lf 1335429) (lf 1135002772669693998) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 13825064990) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623812) (lf 126457662455886) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523800663) (lf 107761669537806) (lf 8523800663) (lf 8523800663))) (node (node (lf 13624270987) (lf 1144027563506122759) (lf 13624270987) (lf 13624270987)) (node (lf 11437512781245968695334) (lf 688172) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 140202833862863) (lf 9298276037806919712880) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244303) (lf 108861718052886) (lf 3244303) (lf 3244303))) (node (node (lf 99516071190675) (lf 113254932398108) (lf 99516071190675) (lf 99516071190675)) (node (lf 127008023044291) (lf 7896044232040197341236) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500754985) (lf 124805576458276) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490133) (lf 14765309990) (lf 3490133) (lf 3490133))) (node (node (lf 53328528793629) (lf 1117010363385823260) (lf 53328528793629) (lf 53328528793629)) (node (lf 43435743043599) (lf 1144040757645852726) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114718439) (lf 82472767504396) (lf 17114718439) (lf 17114718439)) (lf 3506559))) (node (node (node (lf 565253) (lf 1026919677798285319) (lf 565253) (lf 565253)) (node (lf 16040468655) (lf 15301640222) (lf 16040468655) (lf 16040468655)) (node (lf 119311441649815) (lf 1080987063388209236) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466033208) (lf 693635713455046676) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 783705509597364358) (lf 14362386518) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16711622825) (lf 1035953265466703916) (lf 16711622825) (lf 16711622825)) (node (lf 123710025179345) (lf 1022405085873045518) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244321) (lf 999895884634652698) (lf 3244321) (lf 3244321))) (node (node (lf 1253401) (lf 360476) (lf 1253401) (lf 1253401)) (node (lf 7047094345) (lf 8412679166894570913844) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 16845766704) (lf 614443) (lf 614443)) (node (lf 3424613) (lf 118759604551736) (lf 3424613) (lf 3424613))) (node (node (lf 11476983971) (lf 1080990361923141660) (lf 11476983971) (lf 11476983971)) (node (lf 122609439662223) (lf 9150512904345811009594) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507124990160) (lf 792710507210866700) (lf 132507124990160) (lf 132507124990160)) (lf 126452897726492))) (node (node (node (lf 598021) (lf 125353251864630) (lf 598021) (lf 598021)) (node (lf 1466419) (lf 810743593928343596) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 9150621006130030886998) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072701) (lf 882786897804951572) (lf 2072701) (lf 2072701))) (node (node (lf 9731956877) (lf 16107044871) (lf 9731956877) (lf 9731956877)) (node (lf 8388976669) (lf 102266258800686) (lf 8388976669) (lf 8388976669)) (node (lf 811043) (lf 16845537300) (lf 811043) (lf 811043)) (node (lf 3211569) (lf 91270202834976) (lf 3211569) (lf 3211569))) (node (node (lf 12416393365) (lf 102258474139676) (lf 12416393365) (lf 12416393365)) (node (lf 13893197963) (lf 9371972909123995729972) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 1022435876628267088) (lf 1941613) (lf 1941613)) (node (lf 3539307) (lf 14899871824) (lf 3539307) (lf 3539307))) (node (node (lf 88859811120685952419553286) (lf 136347495268382) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62128917192721) (lf 125356808634426) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023651) (lf 5903624714399380570126) (lf 2023651) (lf 2023651)) (lf 245765))) (node (node (node (lf 1384601) (lf 1116994971095728186) (lf 1384601) (lf 1384601)) (node (lf 31339638464533) (lf 5637586988) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930329) (lf 138553901154406) (lf 136904298930329) (lf 136904298930329)) (node (lf 3416479) (lf 6789122477532624715798) (lf 3416479) (lf 3416479))) (node (node (lf 1812127763) (lf 1144039658604183652) (lf 1812127763) (lf 1812127763)) (node (lf 55531042054213) (lf 9371909855430677545006) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 972862188551864346) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 96768029491236) (lf 3195205) (lf 3195205))) (node (node (lf 15944730714125) (lf 1080976068271767580) (lf 15944730714125) (lf 15944730714125)) (node (lf 114912724033677) (lf 688182) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484301) (lf 1818723) (lf 16980484301) (lf 16980484301)) (lf 3449251)) (node (node (lf 11879653543) (lf 1135006070465789982) (lf 11879653543) (lf 11879653543)) (node (lf 132506252353681) (lf 13690896460) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389566517) (lf 84671925010446) (lf 8389566517) (lf 8389566517)) (lf 125353251864620))))) (node (node (node (node (node (lf 548869) (lf 139646903238700) (lf 548869) (lf 548869)) (node (lf 3154485291) (lf 138546787041310) (lf 3154485291) (lf 3154485291)) (node (lf 8855446076609906933904) (lf 136353133035596) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16712114405) (lf 990879888481452046) (lf 16712114405) (lf 16712114405))) (node (node (lf 1006739467) (lf 112159112200268) (lf 1006739467) (lf 1006739467)) (node (lf 828761849185206420) (lf 963872580610506796) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9150593986187843141784) (lf 138555109113976) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3178761) (lf 6125057705276382412822) (lf 3178761) (lf 3178761))) (node (node (lf 10403111059) (lf 1135033558995271782) (lf 10403111059) (lf 10403111059)) (node (lf 8412634141899923931268) (lf 136351119769646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 16845586458) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457357) (lf 114360215797796) (lf 3457357) (lf 3457357))) (node (node (lf 2214830093) (lf 1080977167783411740) (lf 2214830093) (lf 2214830093)) (node (lf 130305886822541) (lf 1117010363385823286) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 999877191997177868) (lf 7584210991) (lf 7584210991)) (lf 3391869))) (node (node (node (lf 1597575) (lf 927840484519739397) (lf 1597575) (lf 1597575)) (node (lf 26941189316623) (lf 688158) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 9298276019115222040654) (lf 1761367) (lf 1761367)) (node (lf 17114800375) (lf 122055320993806) (lf 17114800375) (lf 17114800375))) (node (node (lf 81000833945388945089052676) (lf 125353251864660) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 66524279136297) (lf 1026938369496236076) (lf 66524279136297) (lf 66524279136297)) (node (lf 1144037465621446862) (lf 1022407284762116108) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3277077) (lf 14765178902) (lf 3277077) (lf 3277077))) (node (node (lf 98966248267908) (lf 126450682544156) (lf 98966248267908) (lf 98966248267908)) (node (lf 8486466157489772093574) (lf 9297996781644673400884) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500738601) (lf 1022425978204897318) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211609) (lf 882802290967740464) (lf 3211609) (lf 3211609))) (node (node (lf 10625756950164750401552) (lf 16107044892) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 114912858300615) (lf 112162668904506) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 7231844329804901122060) (lf 16040714415) (lf 16040714415)) (lf 9060057116))) (node (node (node (lf 122887) (lf 1135006071070359604) (lf 122887) (lf 122887)) (node (lf 8781442908838841073806) (lf 17046683678) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804653068439) (lf 1117019159478976596) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905708437688) (lf 990879888884105236) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1187857) (lf 1080981567239487574) (lf 1187857) (lf 1187857)) (node (lf 12550758555) (lf 6862999539014284247086) (lf 12550758555) (lf 12550758555)) (node (lf 123709890896033) (lf 16845488142) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227941) (lf 999913476820959258) (lf 3227941) (lf 3227941))) (node (node (lf 2214797333) (lf 138546786959388) (lf 2214797333) (lf 2214797333)) (node (lf 14027399365) (lf 123157382692916) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 12348842040) (lf 1941707) (lf 1941707)) (node (lf 3424615) (lf 972885278631592004) (lf 3424615) (lf 3424615))) (node (node (lf 810740302977712260) (lf 1144046255204073500) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8781650092566125297806) (lf 1008908577555513402) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132506990543024) (lf 882782499758440460) (lf 132506990543024) (lf 132506990543024)) (lf 138547391594524))) (node (node (node (lf 1187975) (lf 136348502523958) (lf 1187975) (lf 1187975)) (node (lf 12550840499) (lf 1135002771930857516) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769369) (lf 131956428636256) (lf 66526963769369) (lf 66526963769369)) (node (lf 139105000063196) (lf 114359142055956) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 11879456909) (lf 17046683653) (lf 11879456909) (lf 11879456909)) (node (lf 17047175342) (lf 9297996778346138517550) (lf 17047175342) (lf 17047175342)) (node (lf 1876069) (lf 1022435872735952918) (lf 1876069) (lf 1876069)) (node (lf 3178809) (lf 107762877497376) (lf 3178809) (lf 3178809))) (node (node (lf 1269787) (lf 12482723868) (lf 1269787) (lf 1269787)) (node (lf 59928820162573) (lf 9372026952319524274228) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389501029) (lf 15235416144) (lf 8389501029) (lf 8389501029)) (node (lf 3457393) (lf 14496366680) (lf 3457393) (lf 3457393))) (node (node (lf 1035923583015338118) (lf 837765192095219742) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123709085573325) (lf 139650460008506) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 81373390077966) (lf 1859795) (lf 1859795)) (lf 138547525812254)))) (node (node (node (node (lf 286731) (lf 837765197128482862) (lf 286731) (lf 286731)) (node (lf 12550758563) (lf 1026922976333217822) (lf 12550758563) (lf 12550758563)) (node (lf 5704933395) (lf 9298194953222417596492) (lf 5704933395) (lf 5704933395)) (node (lf 16443547829) (lf 90169483231246) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812062219) (lf 1144026464464650316) (lf 1812062219) (lf 1812062219)) (node (lf 1098977826827436180) (lf 1116994970222805036) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15034196172) (lf 9372063005305799114848) (lf 15034196172) (lf 15034196172)) (node (lf 3293449) (lf 91269531746326) (lf 3293449) (lf 3293449))) (node (node (lf 14161240211) (lf 1144052852743716988) (lf 14161240211) (lf 14161240211)) (node (lf 1630279) (lf 9371981913024715604014) (lf 1630279) (lf 1630279)) (node (lf 1108012517094375590) (lf 10738425888) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490127) (lf 11006705700) (lf 3490127) (lf 3490127))) (node (node (lf 18144022421519) (lf 131948912214044) (lf 18144022421519) (lf 18144022421519)) (node (lf 8707800064226900869260) (lf 15435874358) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735119) (lf 7231790286609372577804) (lf 8523735119) (lf 8523735119)) (lf 3506557))) (node (node (node (lf 1335443) (lf 963869285229969460) (lf 1335443) (lf 1335443)) (node (lf 11142328842871013425166) (lf 138546787287070) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12618104419557713788950) (lf 1144031961552699476) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114783959) (lf 6789077440436839301140) (lf 17114783959) (lf 17114783959))) (node (node (lf 112159649513604) (lf 131950321729620) (lf 112159649513604) (lf 112159649513604)) (node (lf 11511308765289750364184) (lf 16107044908) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 193520556769360) (lf 1022435872064864268) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227927) (lf 6789122479731647971354) (lf 3227927) (lf 3227927))) (node (node (lf 84023517438318590189256710) (lf 139646432690204) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5436416071) (lf 8486421107193269551156) (lf 5436416071) (lf 5436416071)) (node (lf 108807751456828358694338600) (lf 15235072038) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3318163) (lf 118759067680816) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 1026943867054456860) (lf 1335331) (lf 1335331)) (node (lf 131405666967751) (lf 9150503897146556252218) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129454063665) (lf 87970325725196) (lf 62129454063665) (lf 62129454063665)) (lf 117656670355484))) (node (node (node (lf 1171591) (lf 112159246352438) (lf 1171591) (lf 1171591)) (node (lf 11216124826914660876304) (lf 1144039658134208542) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076770979996205891734) (lf 1135043453861691476) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905573990584) (lf 7305658332095684329492) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 5435957263) (lf 1144031961552699399) (lf 5435957263) (lf 5435957263)) (node (lf 8389091381) (lf 9297969756748374245422) (lf 8389091381) (lf 8389091381)) (node (lf 1013431976714764448) (lf 1022413882368851988) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260711) (lf 14765211674) (lf 3260711) (lf 3260711))) (node (node (lf 5972959257) (lf 963869282075574300) (lf 5972959257) (lf 5972959257)) (node (lf 5302231115) (lf 136351522422836) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 107760394764356) (lf 1958091) (lf 1958091)) (node (lf 3228009) (lf 936857581124190278) (lf 3228009) (lf 3228009))) (node (node (lf 1026919682362613892) (lf 98959536521246) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 53331750412365) (lf 1135009369000935482) (lf 53331750412365) (lf 53331750412365)) (node (lf 111830139851395718072385586) (lf 114358605185036) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 98965106622494))) (node (node (node (lf 1187973) (lf 963872580610506757) (lf 1187973) (lf 1187973)) (node (lf 12550824083) (lf 98961684070444) (lf 12550824083) (lf 12550824083)) (node (lf 103972048137830297449857048) (lf 126459138850916) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 210015244730486) (lf 14765162516) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 14027202705) (lf 1135030259721961477) (lf 14027202705) (lf 14027202705)) (node (lf 12416589985) (lf 9298077843139431333934) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076771388835266596) (lf 15234940950) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309881) (lf 14765260832) (lf 3309881) (lf 3309881))) (node (node (lf 12483518610) (lf 1144016568389681180) (lf 12483518610) (lf 12483518610)) (node (lf 114912724082885) (lf 13690830902) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389500973) (lf 14496325720) (lf 8389500973) (lf 8389500973)) (lf 3424627)) (node (node (lf 3825541159) (lf 1080959575597105182) (lf 3825541159) (lf 3825541159)) (node (lf 132505178595473) (lf 9150611983537613340730) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007157) (lf 7969669057857863204878) (lf 2007157) (lf 2007157)) (lf 8925921324)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11678031918) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 1144016568389681182) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972369477) (lf 1135020364117213262) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147479) (lf 999900281875922958) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624254603) (lf 13825515598) (lf 13624254603) (lf 13624254603)) (node (lf 31339772698647) (lf 13690830892) (lf 31339772698647) (lf 31339772698647)) (node (lf 138553499295948) (lf 9298276031209849946212) (lf 138553499295948) (lf 138553499295948)) (node (lf 3260685) (lf 999900282412793878) (lf 3260685) (lf 3260685))) (node (node (lf 83418980732527781374738436) (lf 3624124444) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 98530627489893313900199942) (lf 7527109350565335220276) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642343) (lf 1022431475628900388) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375445) (lf 882796793409601574) (lf 3375445) (lf 3375445))) (node (node (lf 1318945) (lf 14362001436) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 17046683702) (lf 1695823) (lf 1695823)) (node (lf 17114734831) (lf 81373255860236) (lf 17114734831) (lf 17114734831)) (lf 3408255))) (node (node (node (lf 106501) (lf 1008905281503756340) (lf 106501) (lf 106501)) (node (lf 97318524510351) (lf 1117010363385823262) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311441748119) (lf 16643981396) (lf 119311441748119) (lf 119311441748119)) (node (lf 66527500640313) (lf 7231817312605183361044) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 81604190059559036492267526) (lf 138546787287047) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12416622761) (lf 1026943867054456876) (lf 12416622761) (lf 12416622761)) (node (lf 123710025212121) (lf 1022398488803180558) (lf 123710025212121) (lf 123710025212121)) (node (lf 3490079) (lf 87971265249306) (lf 3490079) (lf 3490079))) (node (node (lf 963853893275631750) (lf 113254932512796) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5973286981) (lf 12080283700) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 11811971120) (lf 893003) (lf 893003)) (node (lf 3514795) (lf 107764488110136) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 1080989262411497500) (lf 11208532131) (lf 11208532131)) (node (lf 131405666967695) (lf 113262180548666) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488242360368) (lf 91268860657676) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 229383))) (node (node (node (lf 139269) (lf 1089590) (lf 139269) (lf 139269)) (node (lf 16174686377) (lf 1135043453861691422) (lf 16174686377) (lf 16174686377)) (node (lf 53332287348821) (lf 136353804124246) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072827) (lf 101165002326036) (lf 2072827) (lf 2072827))) (node (node (lf 3288604689) (lf 15436128358) (lf 3288604689) (lf 3288604689)) (node (lf 3557138461) (lf 7600896323561772761134) (lf 3557138461) (lf 3557138461)) (node (lf 827491) (lf 1022435872601735188) (lf 827491) (lf 827491)) (node (lf 3457327) (lf 6125057710773940551712) (lf 3457327) (lf 3457327))) (node (node (lf 12416393367) (lf 1035926877187244060) (lf 12416393367) (lf 12416393367)) (node (lf 13758980291) (lf 8486529193584326639668) (lf 13758980291) (lf 13758980291)) (node (lf 2056363) (lf 124809469542470) (lf 2056363) (lf 2056363)) (node (lf 3391851) (lf 14899789894) (lf 3391851) (lf 3391851))) (node (node (lf 56628540203047) (lf 5637505054) (lf 56628540203047) (lf 56628540203047)) (node (lf 62128917192781) (lf 9298122885732774887482) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007251) (lf 14765096972) (lf 2007251) (lf 2007251)) (lf 102258473943047))) (node (node (node (lf 1253521) (lf 1026922976333217797) (lf 1253521) (lf 1253521)) (node (lf 31339638579221) (lf 1135006070465789996) (lf 31339638579221) (lf 31339638579221)) (node (lf 136903762043081) (lf 139653278580836) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114718431) (lf 7674539171474529533974) (lf 17114718431) (lf 17114718431))) (node (node (lf 1812111379) (lf 1080989263955099748) (lf 1812111379) (lf 1812111379)) (node (lf 13624729795) (lf 11677630510) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260004) (lf 1022425977399590938) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244349) (lf 91270471270436) (lf 3244349) (lf 3244349))) (node (node (lf 18143888236565) (lf 13690830876) (lf 18143888236565) (lf 18143888236565)) (node (lf 121509793849485) (lf 1026933971449659446) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177933) (lf 1802339) (lf 16175177933) (lf 16175177933)) (lf 3375481)) (node (node (lf 3825606697) (lf 12080021534) (lf 3825606697) (lf 3825606697)) (node (lf 123709085556881) (lf 9372026955618059157562) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121131061) (lf 6789095451536813932558) (lf 8121131061) (lf 8121131061)) (lf 360453)))) (node (node (node (node (lf 1597573) (lf 1144009971790233646) (lf 1597573) (lf 1597573)) (node (lf 3288702989) (lf 1035941170838618142) (lf 3288702989) (lf 3288702989)) (node (lf 12544308436063486623764) (lf 131955220676686) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800631) (lf 108861181181966) (lf 8523800631) (lf 8523800631))) (node (node (lf 11476885643) (lf 117656670355540) (lf 11476885643) (lf 11476885643)) (node (lf 11437512781245968695318) (lf 131948912214060) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 140202699579599) (lf 1022398488668962828) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260687) (lf 990906277297782806) (lf 3260687) (lf 3260687))) (node (node (lf 810731505810817156) (lf 5637390364) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 127008023109831) (lf 102266661453876) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 11006664740) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408215) (lf 14899527718) (lf 3408215) (lf 3408215))) (node (node (lf 53328528777233) (lf 1144031961552699420) (lf 53328528777233) (lf 53328528777233)) (node (lf 12322920481182758551622) (lf 1135039055815114806) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040911055) (lf 990876589812301836) (lf 16040911055) (lf 16040911055)) (lf 9060139013))) (node (node (node (lf 1155205) (lf 1035926879268028468) (lf 1155205) (lf 1155205)) (node (lf 131403519221903) (lf 15435874334) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804250415255) (lf 1035953265466703956) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643491687329514818043960) (lf 84672327663636) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 927820697673220230) (lf 1008923970718318597) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16711622809) (lf 1080990361923141676) (lf 16711622809) (lf 16711622809)) (node (lf 123710025179297) (lf 1022431474152505358) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277089) (lf 96767358402586) (lf 3277089) (lf 3277089))) (node (node (lf 1677910037) (lf 123151745122332) (lf 1677910037) (lf 1677910037)) (node (lf 7047159881) (lf 8486466143189543338036) (lf 7047159881) (lf 7047159881)) (node (lf 109412288176133264657432618) (lf 1022425979412856888) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457381) (lf 14765457464) (lf 3457381) (lf 3457381))) (node (node (lf 1351717) (lf 1117019159478976540) (lf 1351717) (lf 1351717)) (node (lf 131406606491791) (lf 9298086856935755857978) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507124990128) (lf 96766418878476) (lf 132507124990128) (lf 132507124990128)) (lf 131950321729564))) (node (node (node (lf 598033) (lf 125353386082358) (lf 598033) (lf 598033)) (node (lf 3691421747) (lf 837765192095219756) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 9150666042126304673878) (lf 66526963769429) (lf 66526963769429)) (node (lf 1711436586065756268) (lf 107762072190996) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805715087) (lf 16643981317) (lf 10805715087) (lf 10805715087)) (node (lf 1423169371576303644) (lf 8264979110216524578862) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 1876195) (lf 1022401787874983958) (lf 1876195) (lf 1876195)) (node (lf 3309873) (lf 999895885037305888) (lf 3309873) (lf 3309873))) (node (node (lf 14563877013) (lf 442396) (lf 14563877013) (lf 14563877013)) (node (lf 927853687049044106) (lf 8855473082258443518004) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194661) (lf 124809335406672) (lf 7584194661) (lf 7584194661)) (node (lf 3285391) (lf 13959495760) (lf 3285391) (lf 3285391))) (node (node (lf 783718705347707014) (lf 138546786959390) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 101553310987325458780586000) (lf 126456320278586) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 7969660050658608447502) (lf 2023635) (lf 2023635)) (lf 1105950))) (node (node (node (lf 1646745) (lf 1135009369605242938) (lf 1646745) (lf 1646745)) (node (lf 3557072917) (lf 442412) (lf 3557072917) (lf 3557072917)) (node (lf 1117015867454570696) (lf 139653412798566) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3482023) (lf 7674566193072293806102) (lf 3482023) (lf 3482023))) (node (node (lf 10134659219) (lf 1144039658738401380) (lf 10134659219) (lf 10134659219)) (node (lf 55531042086981) (lf 123156980039726) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 1022435873004388378) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293509) (lf 7231952429390097743908) (lf 3293509) (lf 3293509))) (node (node (lf 1946378261) (lf 1117004865827602460) (lf 1946378261) (lf 1946378261)) (node (lf 130306960662733) (lf 123151745450038) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 1859806) (lf 1957999) (lf 1957999)) (lf 3506553)) (node (node (lf 12416524455) (lf 1144013269854748702) (lf 12416524455) (lf 12416524455)) (node (lf 8855446076609906966728) (lf 1144026463994544204) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7852564565) (lf 6125039686479826386958) (lf 7852564565) (lf 7852564565)) (lf 126452897726508))))) (node (node (node (node (node (lf 90119) (lf 810743593928343557) (lf 90119) (lf 90119)) (node (lf 3959791659) (lf 139646432886814) (lf 3959791659) (lf 3959791659)) (node (lf 8855446076609772716176) (lf 138552156323916) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16712114357) (lf 999887087736193038) (lf 16712114357) (lf 16712114357))) (node (node (lf 1812045835) (lf 963882479369502796) (lf 1812045835) (lf 1812045835)) (node (lf 1098979476296319140) (lf 12482723884) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1117015867454455960) (lf 139654620758136) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3211529) (lf 90170020102166) (lf 3211529) (lf 3211529))) (node (node (lf 12013723795) (lf 1144040757645852679) (lf 12013723795) (lf 12013723795)) (node (lf 1026930679425286276) (lf 138550143057966) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805189808295) (lf 124805308022816) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490125) (lf 118758262374436) (lf 3490125) (lf 3490125))) (node (node (lf 1946329101) (lf 1135020364117164060) (lf 1946329101) (lf 1946329101)) (node (lf 130306960629901) (lf 1144031961552699446) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735143) (lf 78074720927756) (lf 8523735143) (lf 8523735143)) (lf 3416479))) (node (node (node (lf 1204363) (lf 927840488210939956) (lf 1204363) (lf 1204363)) (node (lf 25841409253391) (lf 123151745450014) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106587207) (lf 14362001492) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130791) (lf 14899331086) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017453136398098436) (lf 125351037140999) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 66524279136281) (lf 15033172012) (lf 66524279136281) (lf 66524279136281)) (node (lf 139652943757518) (lf 1022418279878557708) (lf 139652943757518) (lf 139652943757518)) (node (lf 3293461) (lf 122055857864726) (lf 3293461) (lf 3293461))) (node (node (lf 1237015) (lf 131948911771676) (lf 1237015) (lf 1237015)) (node (lf 8486466157489704943750) (lf 9371783757939645825076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 1022431475763118118) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227993) (lf 107763951239216) (lf 3227993) (lf 3227993))) (node (node (lf 15100813465) (lf 16643981340) (lf 15100813465) (lf 15100813465)) (node (lf 122609573945547) (lf 8265060181606887161914) (lf 122609573945547) (lf 122609573945547)) (node (lf 1974385) (lf 990879888347234316) (lf 1974385) (lf 1974385)) (lf 98964972404764))) (node (node (node (lf 188423) (lf 1144013270325116980) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 1035953265466703902) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571270) (lf 1135033558256894036) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1121531563521802424) (lf 999887088138846228) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1140973581) (lf 1080981567373705302) (lf 1140973581) (lf 1140973581)) (node (lf 1126002723126591642) (lf 7527082325669036064814) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709622460577) (lf 1022401787740766228) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309861) (lf 114359544709146) (lf 3309861) (lf 3309861))) (node (node (lf 3825410069) (lf 139646432804892) (lf 3825410069) (lf 3825410069)) (node (lf 14564270277) (lf 125356405981236) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 15235219512) (lf 1941675) (lf 1941675)) (node (lf 3457383) (lf 14765555780) (lf 3457383) (lf 3457383))) (node (node (lf 1026913085091496068) (lf 1135043453861691420) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8781650092566125265038) (lf 1026922976333430842) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958547) (lf 107761535320076) (lf 958547) (lf 958547)) (lf 139646903238684))) (node (node (node (lf 1253511) (lf 138547391594550) (lf 1253511) (lf 1253511)) (node (lf 12148170915) (lf 98959670804524) (lf 12148170915) (lf 12148170915)) (node (lf 103971162662587912732344344) (lf 136354475212896) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089087) (lf 972858890352525332) (lf 2089087) (lf 2089087))) (node (node (lf 14026940557) (lf 17046741118) (lf 14026940557) (lf 14026940557)) (node (lf 1515697) (lf 918829987132964910) (lf 1515697) (lf 1515697)) (node (lf 57731139018789) (lf 124809469149206) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211577) (lf 990906277968871456) (lf 3211577) (lf 3211577))) (node (node (lf 32437673631771) (lf 1080966172666970140) (lf 32437673631771) (lf 32437673631771)) (node (lf 12249124497688531386436) (lf 9372080995515052818484) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693645) (lf 120960775381080) (lf 7315693645) (lf 7315693645)) (node (lf 3482023) (lf 1818844) (lf 3482023) (lf 3482023))) (node (node (lf 1384489) (lf 95663149137950) (lf 1384489) (lf 1384489)) (node (lf 132505178595533) (lf 8855446063959214129210) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859763) (lf 6789077437138304417806) (lf 1859763) (lf 1859763)) (lf 95666437472300)))) (node (node (node (node (lf 548875) (lf 837765197262700590) (lf 548875) (lf 548875)) (node (lf 12550758539) (lf 1080966172666970142) (lf 12550758539) (lf 12550758539)) (node (lf 14430134467) (lf 9372026965513663807564) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 7305658328797149446158) (lf 2023543) (lf 2023543))) (node (node (lf 9597722763) (lf 113255335444485) (lf 9597722763) (lf 9597722763)) (node (lf 1098979476296204436) (lf 1135009369000722476) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16913268957) (lf 9298194966416557129828) (lf 16913268957) (lf 16913268957)) (node (lf 3326217) (lf 999895884366217238) (lf 3326217) (lf 3326217))) (node (node (lf 1220629) (lf 2953035804) (lf 1220629) (lf 1220629)) (node (lf 47834058006599) (lf 837768490630168628) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870067985174806694) (lf 16845635616) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 792724800862027814) (lf 3244369) (lf 3244369))) (node (node (lf 17044242358287) (lf 136347495596060) (lf 17044242358287) (lf 17044242358287)) (node (lf 8707854109071898132620) (lf 16107044918) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735087) (lf 990873291277369356) (lf 8523735087) (lf 8523735087)) (lf 3539325))) (node (node (node (lf 1597587) (lf 12080021509) (lf 1597587) (lf 1597587)) (node (lf 11142328842320922066958) (lf 139646433132574) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 103367511405016791359471638) (lf 15033172052) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781975) (lf 990874391325884436) (lf 16577781975) (lf 16577781975))) (node (node (lf 112159850864772) (lf 136347495596039) (lf 112159850864772) (lf 112159850864772)) (node (lf 94300641405253634983526424) (lf 16643981356) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 193520556769312) (lf 124803965845516) (lf 193520556769312) (lf 193520556769312)) (node (lf 3277079) (lf 7674566195271317061658) (lf 3277079) (lf 3277079))) (node (node (lf 84023517546404981246148614) (lf 98959536521244) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 5973286983) (lf 9371864822732938641460) (lf 5973286983) (lf 5973286983)) (node (lf 108807751488355205353373736) (lf 11141079078) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3375457) (lf 14765391920) (lf 3375457) (lf 3375457))) (node (node (lf 2617548835) (lf 1080987063388209180) (lf 2617548835) (lf 2617548835)) (node (lf 114912858267791) (lf 9298077849736501100602) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992464) (lf 6789140486433576091660) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 117656804573212))) (node (node (node (lf 1237127) (lf 113254932594693) (lf 1237127) (lf 1237127)) (node (lf 11879702697) (lf 1117019159478976542) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002144061472918) (lf 1144050653250650196) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024123) (lf 91269397528596) (lf 1024123) (lf 1024123))) (node (node (lf 2214731789) (lf 15301640197) (lf 2214731789) (lf 2214731789)) (node (lf 3959791645) (lf 11677384750) (lf 3959791645) (lf 3959791645)) (node (lf 1013431976714698912) (lf 1022418280415428628) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359023) (lf 122056126300186) (lf 3359023) (lf 3359023))) (node (node (lf 5973155865) (lf 12080021532) (lf 5973155865) (lf 5973155865)) (node (lf 5302214723) (lf 138550545711156) (lf 5302214723) (lf 5302214723)) (node (lf 1958059) (lf 15235317828) (lf 1958059) (lf 1958059)) (node (lf 3260777) (lf 114362497499206) (lf 3260777) (lf 3260777))) (node (node (lf 1368103) (lf 3624239134) (lf 1368103) (lf 1368103)) (node (lf 62127843434573) (lf 1144016568389894202) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023669) (lf 990910674673270796) (lf 2023669) (lf 2023669)) (lf 3624124421))) (node (node (node (lf 1253509) (lf 12482723845) (lf 1253509) (lf 1253509)) (node (lf 837768498751226002) (lf 12080021548) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123709622509769) (lf 131956697071716) (lf 123709622509769) (lf 123709622509769)) (node (lf 210015244730478) (lf 14899380244) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 7674638256168252850316) (lf 1035953267547095140) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12349472928) (lf 113261375242286) (lf 12349472928) (lf 12349472928)) (node (lf 130307497435301) (lf 16845553686) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391803) (lf 122056528953376) (lf 3391803) (lf 3391803))) (node (node (lf 12483518602) (lf 927853678659469340) (lf 12483518602) (lf 12483518602)) (node (lf 121510062301387) (lf 1135019264605519926) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315497005) (lf 15235481688) (lf 7315497005) (lf 7315497005)) (lf 3473779)) (node (node (lf 7046766631) (lf 1116988373152940062) (lf 7046766631) (lf 7046766631)) (node (lf 123709085556937) (lf 9298185936127558189114) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389599349) (lf 990874390923231246) (lf 8389599349) (lf 8389599349)) (lf 9060139052)))) (node (node (node (node (lf 1138821) (lf 1026916379263352837) (lf 1138821) (lf 1138821)) (node (lf 3020251149) (lf 13690830878) (lf 3020251149) (lf 3020251149)) (node (lf 48933972254741) (lf 9298122896727891165262) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 101164599672846) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403045515) (lf 1026933971449659397) (lf 10403045515) (lf 10403045515)) (node (lf 65424767508519) (lf 1080977167783411756) (lf 65424767508519) (lf 65424767508519)) (node (lf 123710025162959) (lf 9298240003512342544486) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293453) (lf 101165136543766) (lf 3293453) (lf 3293453))) (node (node (lf 83418980840614172431630340) (lf 102258473943068) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 98531217821732469624815622) (lf 7600896326860307644468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243913) (lf 1022435873675477028) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391829) (lf 114360350015526) (lf 3391829) (lf 3391829))) (node (node (lf 18144022470681) (lf 1026938369496236060) (lf 18144022470681) (lf 18144022470681)) (node (lf 44535523139599) (lf 1135030259721961526) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175194319) (lf 990874390789013516) (lf 16175194319) (lf 16175194319)) (lf 3441023))) (node (node (node (lf 172037) (lf 1026919677798285317) (lf 172037) (lf 172037)) (node (lf 11879702695) (lf 1144031961552699422) (lf 11879702695) (lf 11879702695)) (node (lf 122610110881991) (lf 16912449620) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543863466164312) (lf 990876590349172756) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 81605370651179753903570950) (lf 139646903238740) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12416622745) (lf 1080987063388209196) (lf 12416622745) (lf 12416622745)) (node (lf 123710025212113) (lf 1022399588314824718) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178785) (lf 90170288537626) (lf 3178785) (lf 3178785))) (node (node (lf 117657945956486) (lf 5637505052) (lf 117657945956486) (lf 117657945956486)) (node (lf 7047028805) (lf 1080962874132299828) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 15235153968) (lf 892971) (lf 892971)) (node (lf 3375461) (lf 108863999754296) (lf 3375461) (lf 3375461))) (node (node (lf 11476967587) (lf 1117018059967332380) (lf 11476967587) (lf 11476967587)) (node (lf 122609439695047) (lf 8265069188806141919290) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507191877809) (lf 6789194529629104635916) (lf 132507191877809) (lf 132507191877809)) (lf 125353386082332))) (node (node (node (lf 204805) (lf 123154362794038) (lf 204805) (lf 204805)) (node (lf 16174686353) (lf 1144050653250650142) (lf 16174686353) (lf 16174686353)) (node (lf 66526426882133) (lf 138552827412566) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089211) (lf 7969876226739257507860) (lf 2089211) (lf 2089211))) (node (node (lf 5436088337) (lf 16107044869) (lf 5436088337) (lf 5436088337)) (node (lf 8389042221) (lf 837765193840148526) (lf 8389042221) (lf 8389042221)) (node (lf 843875) (lf 124804502716436) (lf 843875) (lf 843875)) (node (lf 3506479) (lf 90170691190816) (lf 3506479) (lf 3506479))) (node (node (lf 14563877015) (lf 1080962874132037660) (lf 14563877015) (lf 14563877015)) (node (lf 13758980235) (lf 8855464075059188760628) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 124807858159686) (lf 1663147) (lf 1663147)) (node (lf 3457387) (lf 13288407110) (lf 3457387) (lf 3457387))) (node (node (lf 88858040197222780681601030) (lf 360478) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53331750395921) (lf 9371909862027747311674) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007219) (lf 14899314700) (lf 2007219) (lf 2007219)) (lf 102263641554974))) (node (node (node (lf 1384593) (lf 1026922978548154426) (lf 1384593) (lf 1384593)) (node (lf 3825639461) (lf 1144013269854748716) (lf 3825639461) (lf 3825639461)) (node (lf 136903762043033) (lf 131956831289446) (lf 136903762043033) (lf 136903762043033)) (node (lf 1148555360443678942) (lf 990876590483390486) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3422724115) (lf 1117018060839911524) (lf 3422724115) (lf 3422724115)) (node (lf 1613893) (lf 1135002771931168814) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 936833391532834842) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3350935) (lf 6789194542823244169252) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 1008918473160097820) (lf 18143888236557) (lf 18143888236557)) (node (lf 121510062301381) (lf 1135020364117164086) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484325) (lf 1859804) (lf 16980484325) (lf 16980484325)) (lf 3408249)) (node (node (lf 7046897705) (lf 1026919677798285342) (lf 7046897705) (lf 7046897705)) (node (lf 132505178579089) (lf 9298276008120105762874) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389566565) (lf 7674539167076483022862) (lf 8389566565) (lf 8389566565)) (lf 1089580)))) (node (node (node (node (lf 1138823) (lf 98964972421172) (lf 1138823) (lf 1138823)) (node (lf 3020201997) (lf 1117005965339246622) (lf 3020201997) (lf 3020201997)) (node (lf 102762974708232082422267924) (lf 136353267253326) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986798679) (lf 114358739402766) (lf 7986798679) (lf 7986798679))) (node (node (lf 13624369291) (lf 688133) (lf 13624369291) (lf 13624369291)) (node (lf 11437512780695877238806) (lf 136347495596076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123160269340878) (lf 1022399588180606988) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178773) (lf 999913476552523798) (lf 3178773) (lf 3178773))) (node (node (lf 83572884127876) (lf 117653515780124) (lf 83572884127876) (lf 83572884127876)) (node (lf 7896134315035445444742) (lf 8264979113515059462196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227529) (lf 15235055652) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424599) (lf 11140923430) (lf 3424599) (lf 3424599))) (node (node (lf 10625473221738958618640) (lf 15033171996) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12322920481182758551566) (lf 1144046255204073526) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040911023) (lf 999883789067042828) (lf 16040911023) (lf 16040911023)) (lf 9060384773))) (node (node (node (lf 1220741) (lf 1080962875541815348) (lf 1220741) (lf 1220741)) (node (lf 11745452175) (lf 16107044894) (lf 11745452175) (lf 11745452175)) (node (lf 122609976631495) (lf 1080989262411497556) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872496542763149099064) (lf 6789122476433113088020) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 7600842263877932630150) (lf 1026938369496236037) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1116994424494424216) (lf 1117019159478976556) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123710025113761) (lf 1022435872199081998) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326241) (lf 990893083426488346) (lf 3326241) (lf 3326241))) (node (node (lf 2214797335) (lf 125351036813340) (lf 2214797335) (lf 2214797335)) (node (lf 13490512069) (lf 8855401024664405458996) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 1022431476971077688) (lf 1958125) (lf 1958125)) (node (lf 3506533) (lf 14899675192) (lf 3506533) (lf 3506533))) (node (node (lf 55528894341157) (lf 1135033558256893980) (lf 55528894341157) (lf 55528894341157)) (node (lf 8781650092566125297862) (lf 9371873833230728282170) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1085498367919390896) (lf 7231952416195958210572) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 136348368306204))) (node (node (node (lf 598041) (lf 126452897726518) (lf 598041) (lf 598041)) (node (lf 3959857203) (lf 918829986595848236) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865737) (lf 9298276023513268551766) (lf 66526426865737) (lf 66526426865737)) (node (lf 1139548161054703836) (lf 108861583835156) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11879456911) (lf 16644087928) (lf 11879456911) (lf 11879456911)) (node (lf 1532079) (lf 8412553062806469427246) (lf 1532079) (lf 1532079)) (node (lf 1892579) (lf 1022405086409916438) (lf 1892579) (lf 1892579)) (node (lf 3408183) (lf 96767761055776) (lf 3408183) (lf 3408183))) (node (node (lf 12416458905) (lf 136347495350300) (lf 12416458905) (lf 12416458905)) (node (lf 1679437) (lf 9150620987438333214772) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 124809469624400) (lf 8389533805) (lf 8389533805)) (node (lf 3375473) (lf 120960775422040) (lf 3375473) (lf 3375473))) (node (node (lf 8486285992611741450374) (lf 139646432804894) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 101553901283135817486237712) (lf 131953878499386) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023603) (lf 990873291411587086) (lf 2023603) (lf 2023603)) (lf 125353386082334))) (node (node (node (lf 1646761) (lf 1144016568860000314) (lf 1646761) (lf 1646761)) (node (lf 99517816152213) (lf 138546787041324) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008925627905540248) (lf 136355548954736) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3514795) (lf 990879889018322966) (lf 3514795) (lf 3514795))) (node (node (lf 10403094675) (lf 1080990363332509798) (lf 10403094675) (lf 10403094675)) (node (lf 97926681079912863791333380) (lf 125356003328046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 124804905369626) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162439) (lf 101166076067876) (lf 3162439) (lf 3162439))) (node (node (lf 1946378253) (lf 1144026463994478620) (lf 1946378253) (lf 1946378253)) (node (lf 121510062301325) (lf 138546787287094) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211047) (lf 2056414) (lf 7584211047) (lf 7584211047)) (lf 3187075)) (node (node (lf 11879653541) (lf 102258474139678) (lf 11879653541) (lf 11879653541)) (node (lf 8265082710607389065360) (lf 117661435084876) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7852564533) (lf 6789122473134578204686) (lf 7852564533) (lf 7852564533)) (lf 131950321729580))))) (node (node (node (node (node (lf 155655) (lf 810743599364210734) (lf 155655) (lf 155655)) (node (lf 3959808043) (lf 102260219002910) (lf 3959808043) (lf 3959808043)) (node (lf 5839167571) (lf 139651667968076) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 87970459942926) (lf 16980549861) (lf 16980549861))) (node (node (lf 2885787659) (lf 13691297868) (lf 2885787659) (lf 2885787659)) (node (lf 1098979476296319124) (lf 1008908577555300396) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103322218701) (lf 139654889193596) (lf 139103322218701) (lf 139103322218701)) (node (lf 3227913) (lf 7305658333195195957270) (lf 3227913) (lf 3227913))) (node (node (lf 14161207443) (lf 1144046255673950320) (lf 14161207443) (lf 14161207443)) (node (lf 1026932878448541828) (lf 139649654702126) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1108016365720846534) (lf 10738229280) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408207) (lf 14765293604) (lf 3408207) (lf 3408207))) (node (node (lf 18144022454295) (lf 688156) (lf 18144022454295) (lf 18144022454295)) (node (lf 8707854109071898132676) (lf 15033172022) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927759) (lf 5682263784414951669772) (lf 7449927759) (lf 7449927759)) (lf 3441021))) (node (node (node (lf 1335435) (lf 98964972666932) (lf 1335435) (lf 1335435)) (node (lf 11142328842871013457958) (lf 131948912214046) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 48934106488855) (lf 1080981565829988436) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 9530310670) (lf 16712130775) (lf 16712130775))) (node (node (lf 79174300680324) (lf 126452763508820) (lf 79174300680324) (lf 79174300680324)) (node (lf 66524279119897) (lf 15301640236) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843297) (lf 1022425976460066828) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 14899396630) (lf 3162391) (lf 3162391))) (node (node (lf 47832447049751) (lf 136347495153692) (lf 47832447049751) (lf 47832447049751)) (node (lf 1646665) (lf 112162266251316) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 124805710676006) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277145) (lf 108863462883376) (lf 3277145) (lf 3277145))) (node (node (lf 15100813457) (lf 16912449564) (lf 15100813457) (lf 15100813457)) (node (lf 114912858300559) (lf 8412634134196832010298) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856913489) (lf 999887087601975308) (lf 62129856913489) (lf 62129856913489)) (lf 98965106622492))) (node (node (node (lf 319495) (lf 102263507337270) (lf 319495) (lf 319495)) (node (lf 62125695688749) (lf 1117018059967332382) (lf 62125695688749) (lf 62125695688749)) (node (lf 8191327264458147414166) (lf 1117024657037197396) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1121531563521802424) (lf 87970862596116) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214731791) (lf 1117010363385823237) (lf 2214731791) (lf 2214731791)) (node (lf 3959857197) (lf 810743596075876398) (lf 3959857197) (lf 3959857197)) (node (lf 1013431976714764496) (lf 1022405086275698708) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162407) (lf 999917874867535898) (lf 3162407) (lf 3162407))) (node (node (lf 5972893717) (lf 11677319196) (lf 5972893717) (lf 5972893717)) (node (lf 14564335817) (lf 126455917625396) (lf 14564335817) (lf 14564335817)) (node (lf 1958115) (lf 16845832248) (lf 1958115) (lf 1958115)) (node (lf 3539303) (lf 14899773508) (lf 3539303) (lf 3539303))) (node (node (lf 8412526037914533249156) (lf 1144050653250650140) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8781650092016033906830) (lf 1080966172667183162) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974931) (lf 990900779068473356) (lf 974931) (lf 974931)) (lf 9060057118))) (node (node (node (lf 1384583) (lf 138546787041287) (lf 1384583) (lf 1384583)) (node (lf 12148170899) (lf 837768490630152236) (lf 12148170899) (lf 12148170899)) (node (lf 103972048106303450790821912) (lf 138553498501216) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1720444884832141422) (lf 118757188632596) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 11879587985) (lf 17046683655) (lf 11879587985) (lf 11879587985)) (node (lf 1515681) (lf 112161863598126) (lf 1515681) (lf 1515681)) (node (lf 107598678076773038304280644) (lf 124804636934166) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227961) (lf 114359947362336) (lf 3227961) (lf 3227961))) (node (node (lf 102264984453258) (lf 1116994970222805020) (lf 102264984453258) (lf 102264984453258)) (node (lf 12249124497688531386380) (lf 12482723894) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693613) (lf 124809469689944) (lf 7315693613) (lf 7315693613)) (node (lf 3359091) (lf 1802344) (lf 3359091) (lf 3359091))) (node (node (lf 2751782949) (lf 963865983540641822) (lf 2751782949) (lf 2751782949)) (node (lf 132505178595529) (lf 9371954898024021098554) (lf 132505178595529) (lf 132505178595529)) (node (lf 1728691) (lf 7305586271203111387150) (lf 1728691) (lf 1728691)) (lf 98964972404780)))) (node (node (node (node (lf 286739) (lf 95663149137925) (lf 286739) (lf 286739)) (node (lf 837765199679471754) (lf 1116994970222805022) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14430134419) (lf 9372062994310682837068) (lf 14430134419) (lf 14430134419)) (node (lf 8523817079) (lf 91268994875406) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403029131) (lf 113258623828046) (lf 10403029131) (lf 10403029131)) (node (lf 31339772796967) (lf 1144016568389681196) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553499295948) (lf 9298240002412830916708) (lf 138553499295948) (lf 138553499295948)) (node (lf 3195149) (lf 96767089967126) (lf 3195149) (lf 3195149))) (node (node (lf 46732801187861) (lf 95660598870044) (lf 46732801187861) (lf 46732801187861)) (node (lf 56630687899719) (lf 12080037940) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243941) (lf 1022408385884373028) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260753) (lf 96768163708966) (lf 3260753) (lf 3260753))) (node (node (lf 1288047087694594062) (lf 138546787287068) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 8707854107422429315212) (lf 16643981366) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449731119) (lf 999880490532110348) (lf 7449731119) (lf 7449731119)) (lf 3359103))) (node (node (node (lf 1597603) (lf 12080685108) (lf 1597603) (lf 1597603)) (node (lf 97318524510375) (lf 14362001438) (lf 97318524510375) (lf 97318524510375)) (node (lf 12618104419557713690646) (lf 15301640276) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1144050661371723990) (lf 999881590580625428) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1171471) (lf 138546787287045) (lf 1171471) (lf 1171471)) (node (lf 11511308765289750265880) (lf 16912449580) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 193520556703776) (lf 15234859020) (lf 193520556703776) (lf 193520556703776)) (node (lf 3293463) (lf 990879889286758426) (lf 3293463) (lf 3293463))) (node (node (lf 118207768879251) (lf 3624239132) (lf 118207768879251) (lf 118207768879251)) (node (lf 7047028807) (lf 113261777895476) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 16845684774) (lf 909421) (lf 909421)) (node (lf 3440993) (lf 14899609648) (lf 3440993) (lf 3440993))) (node (node (lf 3422855203) (lf 1135030259721961500) (lf 3422855203) (lf 3422855203)) (node (lf 131406606508239) (lf 9371864826031473524794) (lf 131406606508239) (lf 131406606508239)) (node (lf 13577312605488510992432) (lf 999889286625263628) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 229381))) (node (node (node (lf 1368199) (lf 113258757996598) (lf 1368199) (lf 1368199)) (node (lf 11879702673) (lf 1135033558256893982) (lf 11879702673) (lf 11879702673)) (node (lf 9076798001593970114710) (lf 125358687682646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 792714905257377812) (lf 1040507) (lf 1040507))) (node (node (lf 3288473613) (lf 15301910628) (lf 3288473613) (lf 3288473613)) (node (lf 8389091373) (lf 1026916379263418414) (lf 8389091373) (lf 8389091373)) (node (lf 1013431976446263456) (lf 1022425976996937748) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3408175) (lf 14899429402) (lf 3408175) (lf 3408175))) (node (node (lf 10268893333) (lf 1008905279020367900) (lf 10268893333) (lf 10268893333)) (node (lf 5302214667) (lf 139650057355316) (lf 5302214667) (lf 5302214667)) (node (lf 1859787) (lf 1022431477910601798) (lf 1859787) (lf 1859787)) (node (lf 3309929) (lf 118760544075846) (lf 3309929) (lf 3309929))) (node (node (lf 30239724216359) (lf 102258474057758) (lf 30239724216359) (lf 30239724216359)) (node (lf 62128917192783) (lf 117660227125306) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056437) (lf 118756651761676) (lf 2056437) (lf 2056437)) (lf 9060139038))) (node (node (node (lf 1384581) (lf 12483338298) (lf 1384581) (lf 1384581)) (node (lf 1482805) (lf 1008905279020367916) (lf 1482805) (lf 1482805)) (node (lf 136904298930391) (lf 136354743648356) (lf 136904298930391) (lf 136904298930391)) (node (lf 1720444884832141422) (lf 9932963860) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1204243) (lf 1035953267681312868) (lf 1204243) (lf 1204243)) (node (lf 13356277955) (lf 9298086850338686091310) (lf 13356277955) (lf 13356277955)) (node (lf 134705543946405) (lf 1022405086678351898) (lf 134705543946405) (lf 134705543946405)) (node (lf 3440955) (lf 14899478560) (lf 3440955) (lf 3440955))) (node (node (lf 102264984453258) (lf 112155823800348) (lf 102264984453258) (lf 102264984453258)) (node (lf 114912724082829) (lf 1144026463994478646) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177957) (lf 16846094424) (lf 16175177957) (lf 16175177957)) (lf 3506547)) (node (node (lf 3825541157) (lf 98959670804510) (lf 3825541157) (lf 3825541157)) (node (lf 132505178579145) (lf 9371972912422530613306) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121131109) (lf 999881590177972238) (lf 8121131109) (lf 8121131109)) (lf 102263507337260)))) (node (node (node (node (lf 1204357) (lf 1116988374160179246) (lf 1204357) (lf 1204357)) (node (lf 3288703013) (lf 1080976068271767582) (lf 3288703013) (lf 3288703013)) (node (lf 64327403610133) (lf 125358150811726) (lf 64327403610133) (lf 64327403610133)) (node (lf 8523800679) (lf 882783599270068238) (lf 8523800679) (lf 8523800679))) (node (node (lf 11476787339) (lf 1135020364117164039) (lf 11476787339) (lf 11476787339)) (node (lf 30239992635415) (lf 1135020364117164076) (lf 30239992635415) (lf 30239992635415)) (node (lf 140202833862871) (lf 9298276032309361573990) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162383) (lf 107762206408726) (lf 3162383) (lf 3162383))) (node (node (lf 83418980840616371656237060) (lf 112155286552604) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 98531217821735768226848774) (lf 837768492375031860) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755017) (lf 124809335046180) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424597) (lf 118758396592166) (lf 3424597) (lf 3424597))) (node (node (lf 18144022470673) (lf 1080981565829988380) (lf 18144022470673) (lf 18144022470673)) (node (lf 44535523106831) (lf 1117018059967332406) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194287) (lf 999881590043754508) (lf 16175194287) (lf 16175194287)) (lf 3473791))) (node (node (node (lf 303109) (lf 1026919680013271092) (lf 303109) (lf 303109)) (node (lf 11879702671) (lf 15033171998) (lf 11879702671) (lf 11879702671)) (node (lf 122610110881943) (lf 17046683732) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466164280) (lf 999883789603913748) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 81605370723237347941498886) (lf 14362001413) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16711622837) (lf 1135030259721961516) (lf 16711622837) (lf 16711622837)) (node (lf 123710025212065) (lf 1022401787338113038) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211553) (lf 91269800181786) (lf 3211553) (lf 3211553))) (node (node (lf 117657878806662) (lf 117653515894812) (lf 117657878806662) (lf 117657878806662)) (node (lf 5973352521) (lf 117659824472116) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 11812167728) (lf 909355) (lf 909355)) (node (lf 3391845) (lf 114361557975096) (lf 3391845) (lf 3391845))) (node (node (lf 12013838499) (lf 1144039658134208540) (lf 12013838499) (lf 12013838499)) (node (lf 122609439694991) (lf 8855364999165921312826) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507057660081) (lf 7231916387398939181068) (lf 132507057660081) (lf 132507057660081)) (lf 126452763508764))) (node (node (node (lf 335877) (lf 125351036895237) (lf 335877) (lf 335877)) (node (lf 1080961229026295952) (lf 1144052852273938462) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526963769431) (lf 139652339056726) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056379) (lf 999906879348441108) (lf 2056379) (lf 2056379))) (node (node (lf 5436219409) (lf 16107217008) (lf 5436219409) (lf 5436219409)) (node (lf 8389042205) (lf 7896044228741662457902) (lf 8389042205) (lf 8389042205)) (node (lf 811075) (lf 15234924564) (lf 811075) (lf 811075)) (node (lf 3522863) (lf 747685506053357600) (lf 3522863) (lf 3522863))) (node (node (lf 10805780629) (lf 1144013269854748700) (lf 10805780629) (lf 10805780629)) (node (lf 13893198019) (lf 9150611980239078457396) (lf 13893198019) (lf 13893198019)) (node (lf 9224444023323630321834) (lf 15235334214) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3506539) (lf 14765654096) (lf 3506539) (lf 3506539))) (node (node (lf 88859811084653856798556166) (lf 131948911886366) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192777) (lf 123157785346106) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056439) (lf 9396092940) (lf 2056439) (lf 2056439)) (lf 112159112134686))) (node (node (node (lf 1646737) (lf 1080966174076698682) (lf 1646737) (lf 1646737)) (node (lf 3825639445) (lf 102258474139692) (lf 3825639445) (lf 3825639445)) (node (lf 136904298930377) (lf 136354877866086) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162371) (lf 84672461881366) (lf 3162371) (lf 3162371))) (node (node (lf 5570207763) (lf 1117018059967332359) (lf 5570207763) (lf 5570207763)) (node (lf 55531042021443) (lf 117659421818926) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074083391570215076) (lf 1022431474957811738) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 792723701350400036) (lf 3547567) (lf 3547567))) (node (node (lf 2214830107) (lf 1026932871938015260) (lf 2214830107) (lf 2214830107)) (node (lf 130306155323589) (lf 1144027563506122806) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 2056412) (lf 15906676941) (lf 15906676941)) (lf 3424633)) (node (node (lf 11342766245) (lf 1080962874132037662) (lf 11342766245) (lf 11342766245)) (node (lf 132506252353737) (lf 9372080998813587701818) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389566549) (lf 990876589946519566) (lf 8389566549) (lf 8389566549)) (lf 123151745122309)))) (node (node (node (node (lf 1204359) (lf 837768495663366196) (lf 1204359) (lf 1204359)) (node (lf 7315234829) (lf 1135020364117164062) (lf 7315234829) (lf 7315234829)) (node (lf 12544308434414017740820) (lf 138552290541646) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798647) (lf 118756785979406) (lf 7986798647) (lf 7986798647))) (node (node (lf 42334217805837) (lf 1089620) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515577) (lf 138546787287084) (lf 1515577) (lf 1515577)) (node (lf 139653010940118) (lf 1022401787203895308) (lf 139653010940118) (lf 139653010940118)) (node (lf 3195157) (lf 114359276273686) (lf 3195157) (lf 3195157))) (node (node (lf 810731505810817156) (lf 245788) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8486430125394151096454) (lf 8855274923874838855732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227497) (lf 11006861348) (lf 62129454227497) (lf 62129454227497)) (node (lf 3539287) (lf 7231952435987167510576) (lf 3539287) (lf 3539287))) (node (node (lf 87046200935750735069642768) (lf 15301640220) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12322920481182758518798) (lf 1144052852273938486) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 17114718415) (lf 693631315408535564) (lf 17114718415) (lf 17114718415)) (lf 9059942428))) (node (node (node (lf 1351813) (lf 1116991672560844852) (lf 1351813) (lf 1351813)) (node (lf 11745419407) (lf 16643981342) (lf 11745419407) (lf 11745419407)) (node (lf 135804653068487) (lf 1117018059967332436) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641107641) (lf 7231844334202947633172) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 927837190414786694) (lf 1026938369496236039) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1531963) (lf 1135039055815114796) (lf 1531963) (lf 1531963)) (node (lf 123709890961617) (lf 124804100063246) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522851) (lf 101165404979226) (lf 3522851) (lf 3522851))) (node (node (lf 3825410071) (lf 131948911886364) (lf 3825410071) (lf 3825410071)) (node (lf 14027399367) (lf 9298122882434240004148) (lf 14027399367) (lf 14027399367)) (node (lf 1941731) (lf 1022435875017654328) (lf 1941731) (lf 1941731)) (node (lf 3359079) (lf 12348883000) (lf 3359079) (lf 3359079))) (node (node (lf 88253503491431971867082756) (lf 1117024657037197340) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8191291231262545068174) (lf 963872580610719802) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1085498367919390896) (lf 990893082486964236) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 136347495137287))) (node (node (node (lf 598057) (lf 131950321729590) (lf 598057) (lf 598057)) (node (lf 3959873587) (lf 11677319212) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865689) (lf 9372062999808240975958) (lf 66526426865689) (lf 66526426865689)) (node (lf 139105000128748) (lf 990906277163565076) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 14026940559) (lf 16912449541) (lf 14026940559) (lf 14026940559)) (node (lf 2089147) (lf 8855274920576303972398) (lf 2089147) (lf 2089147)) (node (lf 1859779) (lf 1022425977131155478) (lf 1859779) (lf 1859779)) (node (lf 3424567) (lf 999900283083882528) (lf 3424567) (lf 3424567))) (node (node (lf 14563942553) (lf 138546787041308) (lf 14563942553) (lf 14563942553)) (node (lf 44535388921869) (lf 9298194940028278063156) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194637) (lf 124808529248336) (lf 7584194637) (lf 7584194637)) (node (lf 3408241) (lf 14765719640) (lf 3408241) (lf 3408241))) (node (node (lf 1035920284480454790) (lf 810743593928343582) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 101553901350691461298454544) (lf 136351925076026) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056403) (lf 999880490666328078) (lf 2056403) (lf 2056403)) (lf 131948911771653))) (node (node (node (lf 7379454317793767374980) (lf 927853682350473292) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 101716973625493) (lf 927843783054671916) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867454570648) (lf 138554572243056) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3547567) (lf 999887088273063958) (lf 3547567) (lf 3547567))) (node (node (lf 12013707411) (lf 1080990363466727526) (lf 12013707411) (lf 12013707411)) (node (lf 125907840344261) (lf 126455514972206) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 10335576090) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 107763145932836) (lf 3260743) (lf 3260743))) (node (node (lf 18143888187405) (lf 13825064988) (lf 18143888187405) (lf 18143888187405)) (node (lf 130306155323533) (lf 14362001462) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523751535) (lf 1859688) (lf 8523751535) (lf 8523751535)) (lf 3219847)) (node (node (lf 12416524453) (lf 442398) (lf 12416524453) (lf 12416524453)) (node (lf 8855378520966094717072) (lf 125358016593996) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7852433461) (lf 7674566188674247294990) (lf 7852433461) (lf 7852433461)) (lf 136348368306220))))))
set_option maxRecDepth 524288 in
private def p24162 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e0e32a87828b3b013c2ce507181c6029a7d2c0511f493f4e0268fd29f83194c7e0506f8b163f0a1dac05107693e660fb8f989f2700f47c9411b807a046a836c08f014d076e02781da83bb013c0ee41df809e077a0f1c04f03c50c860288320864b0144192431f80a20c7a18ec05106390c8e02883228ceb195433a41e1809e07820e2c03f038902ae01d80aa824300f4090411d807a047205ec04b0179030602580c08a1b13742864133809a04ca09bc04d026d04d60268134817f012c05f40b9809602e205dc04b017502a601d80a8815b00ec056411f807a047a098c04d0261048e01e812289e7136c27944f589b613d2285c4dd0a15142626e85088a0f137428341c3807e070a0e5c03f0395071e01f81c6839300fc0e4430380820c0a180c04106010c1e0208306860b0104182430980820c22162c657058913de26d84f68cc7194c331465d8ca6197282cc04b20b1413e326904ea0d715bc80e4f6d80823db2834c21b042e36c2833c2df02d519de22b8e1e802719dc00950658172025c04c8556a0c73adc76c81891c1d418671381891da1417e2a8820d041617a482ec40d081e00c282dc3a5096a0ff282cc0df074e415282bc5d10bb2190282ac0990175414e2c680b10cde3eac11650518c061902827c64f190d13c63018f7b09e1413672981731d7d401631384490ba61912584c58d0b0a2c22325c02906b24012324c6490b9a192a80ac4772029412e0b9817f1b3539f62ca83510785380e7578e7d031a380a824c01d003e05a2823c59507ca16fa822c2b70505410e7b58734a083181415b901b207f1774321503d89aa162430f81d309fd10ce2e984330c8940ee7dc8226a06b137481a5039807601041f88390a06f05e467750358c4a408a819c245044d40c67238dab02f23aca817c5910b751c263b28708a03700f401f901aa05b15342df502b892a133a7ddc5890c3e074c7dd822a8d9b1e44366502983ce349a806c061201a0292813c0411e9140962ca83e90b71408e2c88508a043189c2378640a03f165c12885baa03b136c30184f0a0370adc144473b8eca1cea343c7710d0e018235ec711033e1bd435e43df87be23e647c8060a0331ce43bc8786a02f054c03f47258e4a11a2390c7210d4f1df4353501588f201fa3b4c7850ed2172a809cced052634ba7fdcffb0d551c8e391869f8efe1a7a808ca7505962a3a807c061014240362eb8684a0171ae40d1500981e204aa803c1550261401619083c6a0070fe403f50018f2a1b7e3bc86de9fff17f43b5c7790ed6172a7fec6b50d2f1df434b47258e4a3fee3b886b89ff30b94322468f8e8a1bc22ebc77f0d1d15262a485d70b753fde16782cb0fcd175e2e785d705ca190a7fac0e900fd3fce389841a91f323e434348fb8e4a23e63b8870c8d871dc4361416d91f223ec03f416b82da00940b54ff184aa094c03f4fef8ca21cc27f3c6211fcd1c763bc871c8e0f16041e6853b0e0e0e6a385c7330e153fb60b082011fd703ac03f4fe98dc21d163b287449f6b13547da4fe7824e0a727f2c31109f93f8e04a81688cbf15c432f4fe1879216e27efc6bb0d131a240304fdd8d721b9e3b886e68ea702c471247078ea61e1438346eb8e561baa7edc5730b713f662cb85be8eab1d5429d4fd78b2619d23c1c62b0ce919e633c87829f9f3f3c38e466d8c9e19b27eac07700f606a2398c61b0cd519f633e87309f4f01847d382b09fa7040c09b447f891e3d9223dc4530855113623d807b08fd111e22685db088d3f462c6866e9f9f1de43ca4fcd86b20d5c01846698c9e185c2c286688a031354280475189ba166c18d862d0a191a0634087510a753f2e29d82270ea61e14367435386aa0d4c0184fc9805a05a27e3c7430f293f1626f84e100613f0e30c86668e071d943814fc1890e15e43314fbf8ac20f341b3c34b013e0d9a7dec5af0f061e143af4fad9ed61d723c7c5611f6e16bc376c6cd0f221d7236bc57f0ccd19ee7d6878e8733135437686f10cf219ec36787410eaa08b428083990a7519fe33f86d69f7713fc7dcc6d10e871de43a14fb78406091c1134fb5862214027d9cfab044d3ec6103825f05813ebe20384288ccf193c3334fad8f221e02369c7650da53eae36987650f2d16760ed859d03bd3ea615780611f4f1ba4344c75b0d113e96177831e851b00fc0fb81b3038d0a0e14185d505193e8e02781f9046a076a7d0c69f0efe1ada080c0cd033903fe08080ff0bd13e7e01e860502453e7619f83ab07fd3e6e26e85030aad3e660d981c485e70144179835106393e5e1d284b907f90ed61da82f306393e561a88556823703f408d4f9381fa056408d4f91887e10f42f44f8f867e0ea42014f8d9de216ac7734f8b85ca3b72053c03b014d1b063bf86c09f1307dc02781b303bd1bf611a804f03f20782002c00d000a000403083130d061ac63be86fc83230b040c886ed0f0a1ac27c3c6530aea181c32f4f8585720aec03f466f8c9e186c337475780e611f2382c7050a7619f43ab44019ef212aa1fdc3fb00ee10027b9c4d30bfa159c7b94f838af2122a7c0c26305153dfe26d84f09efb0adc1434f7b868a19027bccf6b0e59198632986609eef1e143764f758ca6197a7b9c1bd09d53dc61e584aa9edf193c2c682030cd214ec3c987850ea53db6177833d0c060c127b5c7910f1d) (q (ReplayFast.packedGroup 6 0x7128b8c337095203541ef47738d1a1dca8b7d01909cd45b607c8128a2d70cdc6af505da0ba11222f3c5dd0bce11228b4c20704511dfe19e877ea2cf1ce43ca41ad835a06fa8b2cf7f05fe1dfa8b1c61b224145863368f79095d1de63138778a2bf074c82947798cae098c30282c50aa217a20e8c1d10ef145760ad8122a2b7057c23e80770351456613582c4a2af0384056515582a204d28a9c0db017d454608891478d3e1aa2881c08f02d10da606c80ac8427440c8a889a305be32041098c3118a2101c30c8f8718da193c5c6866b090e300461882fb0aca17ec26987970f2a1cec38b876b09d6107c12c825b037604345a491470515084e8819151090e300461882df1902193c24a8c1b0b160d2c10987970cde2e32109cc011f0e31b417d85650bf6134c39d87030eaa13ac1b482131555454688182df1902268c6318199171a186c8a88c7d0cd61e6433e84ad08b630c28a8c601229f3e0c7ba5103a20631fa8a6c58d0ccd452e30482631eea45262a282c4a28f18245a482d3155545162039106a287114c25651418d261a8a62dc60f0cd5309e8a08c2708b6316a8a0c45708a6311a89fc6010c8144f608181328537096c14d513b840643da5d4cbb707962ea289cc60f224144de039811ca26b166c899c62d0636141a898c1bd0bfa13a2897c5630cb544b62c6866ca25718443b551298c123dd2893c2fb09d544960e98fe69f9b3f342ab512381620d2c116867f0a75440e5c682df22063202890c65b0cf619aa881c61b186217dc33587930cf2440a82fd05f0589447e237910ea1930f8c1a8859b219144762bb911b8c163dfa38ac7150e3544662b5865aa22f02c43b351158b0a43e43ca866ea2270adc324459d8c061672888c62521fd443e31390fea21b0b64555510b8b1619ba884c62321fd441e0938455085543fe30290fea20b098c16251038cb644062b58aaaa1ff0adc32350fd9f8e40f287dc62d0a113fa630f81d3207a3fa414c50f989aa187c3b547918b1e1e4287bc0b10b1e08a287ac6f30d420442879c68d0f013f7e7ef819ca1e3097c7f3447b824e1884203847a9efb18147be50ef82aa04d2876c1fb03c143ae03a8079035143a60ae90e7835201d415e477b8cfa1dea872c0730809438e1318286a1c3054409850df8d3e1a1286ec0730909436e2bb8304a1b3101c20c50d784c617a2139c7170e721dac20d82730c71435619c81f507bb23e41ee50d38f26434633c865aa19f158c2fa865aa19b025c06050cb8122029a864c31b0779431e31485990ce9431615b86429f9f3f3c21550c38c82141c22890c1861610a285fc30b0a0d42f638c878a8b3b1894320864308a20ae4214830b0a0e142c29e859d036613ca85dc2ef0639424e2439092a17316643148506a16f17dc84350b58aea181c32e50b38ede0f023b2c7650c6a42c639f8772a15f196c33c871a85ff15dc17f8f7ea12f15d484b50ad812a02e2855c0fb026142a633c8774a14f0eb47a950a58206428e0a98130a14317bc2888636a13f0254060509d9de23ba43198ee0a01b14447b4c56520191e163c28f68a13715d47bf50998d4e1a0a84bc6071efd425623a8648a12715e432e5091812a02ea847c4c10c9142361f183510779422e2d090898c4619d2126c24f049a01fa39ec4190e321cf2843c5690cb542162888f68a107037c05f50818af23dd283fc59f0f0541f607481a8a0f7167c24c8674a0f33b3c0c38ea6a0ef07f40e550758c02190a839c31f20cb00b4098505b820604c236dc5f108b618d2125c68b0db6092a207c447088a103c098500d85f6139a804c20705813f960fe81c29f77062c7774fb78c463e5e2cf86749f17037405f479184061d521dfc54b077d1e3e78b84fb1e9d1e1679e86331ec11dfe17783208efb144431a477980261a0a3bbc4550c690e662c783988ee300cc806470786961c1a0c8c65103211dbe02590648c970074325476d848e1e3a278c4db09e11d9e26a8fba8ecb18747f2476386da416a219c5db08651d6e02290088eb3160c7db47318c9e1cc23a6c3471f2d1d2e1738f8a89cf134c2734111806a044227ec4d509f9070601b81c0837f00dc0df42fd80720bf2050c0330141028e01980a2814b00cc052412d808a04b2095c045025504a60228128822b00d408a40b3808602ca05bc043016d02d602180b483af011c0eb41d5808e075208bc035022d076602381d8822700d4089431580920c52189c04906250c5e02483168cd7193c33544ff89aa13fa38ac7850e291cde3c287368d1b1e44346473f8f221cfa365c75b0d951a4e3ad86928e671d6c3a6469b8eb61a6a387c75b0e1d1bfe3ad86fe8def1dc43a546c98ee21b22355c7710d551a863b886a083631bdc0d847198e661c62359c7330d651d563b287548e9f1d943b147398ef21dda38bc7790e2d1ca63bc87388deb1bd439447118dea1c42380c6f50e011cae395874e8db71cac36d46c58e561b1237cc77f0df1004e3be80128d8f1df436345cb8ede172a35fc76d0b951a363b385ca8a771d6429d41b18d7e06c2030c68d00c11a2e34580608d0b1a1403046838d060182160c6510581196e326865a89d3134c27444eb89a613aa82ac04b20a9401e0269006a037181480d502389ba408a73ec3e51cf9411e2b99046a07315cc81c465f8ca6197a7ebc6551fad) (ReplayFast.packedGroup 6 0x499e2b784f282171abc094410982160422932c083018a028a931c57709e5498601c83310d11497e1a0807ea46b05d401980d5027a48d292ec0492015496e25b816b24b30b7c24f52578d76067a92ac4f903bd22fe45f81a2a4a7009405341a19ff60682928c38101514816902819c8e4b1c940d14fa182223e840ce524f81c2029a926c34508f9492e06883610145492604280a2894702fc17084a2a48f04a415786af8dd61aba922c083018a02d2921c56f0b7549060ce8fdd055d48fe35b81a2a47b0d1c2628482a47703f491751838092460a00bc017003e01fa136c1b704d948e600a801d00fd48de07f811c8d4b1a9408b5235808a061c7ef5233868e03a41fe40918122024c2ab521f81aa032c6fe51f783ee47da89ec035028e0cdc90f507f82aa44f21d3c3a70766155a24dc49b20fd0bc61788306847715bc8124233846608ec2ab436f81ca0dbc04980a8a46312dc0d44723808e119634586eb0551044e089872308c948be0ad811c8eaf01dc3ab40038dfe1a240018312a45b067c7d08112866700e41998688a457022c0594d87830205dc6c34ce7884e339a3a0c4e90e6f1cdc3a04fc5812a3f12914ccfb095233da913c4a91a7d33266648d1104f63332912c0c7197530ee2898c3a814b0d8406880a4a44709dc0a28110a05304ec07881289a3305841a3848496af136c26e8b5316ae144c5aa4d0f9a1e40a468c52218296050c669521f8d121a8c089521d81b2023405c521b8d1218cc37482b0a433021405050ab82b612125b0c14f21552d765b08b5c999309dc13a8cc89a1f07c40f68d0ea42f06040bb8cc4a427484c3425215819a0354654517b8d0e1a14348869f22f5484e34f8116a4230e04183520f84fe071a906d2030239482e6af84a91ad1359e04680bc8f4f0d043d34d5d9aba12a46b3520999a612a466849bf9afe136c26e89be9887055c0914c3f987e143c621472182561c84232520181fa04824dfc9bf2402481e289851b13612d862878b6089df053c27752058d6a1a9c09441c789b613840e35203804a02a266fc13d0255092e024804519bd034e069824a9a8b35fc6b686331a89480626d84dd137214444d951ff89ba13840ef51fd9a9a10546b651f589b6137c18247a789ba137c21a83208f4b1e943d3807ea33b35b46b184a91a113db61ba8343060522b601e88ac937f136c26e89b5936a26fc28789ba9aa705640914ce5868603941bc8404998303941fe41c783fe071a47bcd531ace109c67248ad81fa023c7e248a581d6100a420c57f1073183c3334153808a054c6f8450584f2140e08f8de289df03ec08f443986821202140c2ef0609054e0248e1b11ee054c03d813482a710e470f8e27026e054c0248e1b005a03ec1908de30a0613bc30583051c32105445688a50c66139470a82811c1513be0a980471c1e467470a8633115a210420a82791c32382c27783048a07012470d80471c1e140c2e686051eda180c8fa8e191c16105427288a48873012470d80471c1e389c0a98155068204cc24080fb0c0a3db431f86031bc6386470a828d1c1609e4272883882a7011c70780491c36330c660815302aa10e41a08133005a469c282832082a7054c0248e1b11ef110471248bf8d6e1a7c0884153808e383c0248e1b02a614146608cc3234e04da0a9ce1f008e383c0248e1b0efe38640a98f891c1613d471384e5114a22fc22a88f682a747f40a98648a3fb04cc015864923f707ec0ef51f981f6053c09951f78366070a8fac28d0a1146f62f791bca3e7038c075838a9ef3116c3078f79095947c606d90aca3df16dc2da8556a3db17041758648a3d715c489451e9a3d2192423b84790b873fc42e0c5c30a7a17028f4c3f909720fdc8f3cf850c9147962b983f10b71478e300865ea3c3196c85486348ecb160426a85130ec9477e0a98134a3bb1cfc3c0500b8d0e402a8edc51b0c6947663ca87390c691b668dd84e88493033c12480a10bae1b628ebd1bb0c69475631a90b109f9474e31b91d18e721d828e7c5910b7147362c98782a39718cc20c51c98932431a8e3c4991f6d3dee7bd8308a38b15e489451c38bba0a128dbd1b70f2d47061318f81050a056408e51bf8e6e1d7a8dec51b09cd46ee39b8774a373143c27351b78e9e16ba8dac55d0cb53de67bc86668bf315742fc865aa3670f4c25551b19f5a16b28d7c5f70cb546b61fd840501be0f1a82ec0e9098a06a2097c02b004a04bc82e51ab81fe467a8d4c133234f041c08285e8a34b023406c80a6872314f42a5838a87130e442a18388a3470e141b985568d7b035435e83da84d309a410582c4a343044415486a58dd61a928cfc1570239075e27d81d6a33b054c0fd82bc9f2b0c1418085771f29466e36381d5044202e28ccc02b004e05ba1e2c17f02250efe1df83c4a32f12a47b0519581d610128c9c07309051e3e3c78f62a3230394201518f8252463600781d4a317188c32151898a7a152c1c651878206401a8c2d15d023a121430280fe9f7b15747de5183865e1a1a8c0c6090cb90dfe1b7837f0aad45fe0f78037008a04fc344517d805202a2084c1090bd11a56078811280bb07dc0ed405b80ba016c02f81bf0d8a1a9434a917b82220024050517981fa04728bbc08f0151451e0889147025502de04180b6a2eb023406c80ba9f7b3ef432d517383fe))) (q (ReplayFast.packedGroup 6 0x451438e9126a37f146c8df534f8c164c2a975c5f125d54a8626a81d325414d36032811ea26319e488c8aa498c701cc12b4c6198c22d0c6319131154943ce26990f3219d05760ae81a8a617115496fc5f126154b2615092c8956b4b7c97b4ab3956a4c1c55949ab935a26ac983d30710814d2626a9348a6970f947ed53498a264c7a347c5131f621a3c81e52efa1a21dd28afc20322bd434e2bf90d2a3af101c9778794a37b146c8eb91bc8adb0d2c2b6500d8be240327dccfb904594d1e0e99302a68b15fc7e1534384a2411a98fc5f1080e4c7a98dc40726354c2e346871326153f661288fd8a683184c7f9533f8136059a7f9c5f1080e11543468ff284e3146c2ad860f0be209c2274c247236d09c63cb8795260e1cec39c84e904e218da983c51b09a6183c32785f10f2e1e5439d8739260e1daa99dd2f726761cd299ec5710cc54cee2c7834b0d014ce62b78f7e854f17c422f82a70c714cde2c586668a03161428050bfa17e1e1a644c51b191142fe3098455080e1c7485f8428a66b0b3c552533381b602ea893c7950e611ca62b2829f05f617c43948717224e3da40dd863305060434210533189aa16240e98fcaa087210482192f6a65f39ac7af84151e894cb67b58840a6573ba475081871d9110362248447081a0c7a994ceeb1cd605fc6e953278c52408a992c3e526470d441c5515181e204ec8a85099a13204aa18cc3190a0d4c862cc8506a63f184c3b98776a63b0d1418444f7808200fc27b473d8be20bec39e92f6a5d7101c97551cb9ed20bec8e5512b89aa44aa98dc45526174c2c20c5319848a16f298bc5f70c9a101c977531582ca26a2989c07b07fd4c4619c8686a61f0bec1b2530d821e2112985c2f51efd4c263128506a60f18d420991bc8d97013c028850c83ab075436586aca5cb15f4972530583660772981c57d0a26184427f53019ffa067a97fc0f3022145468a88128a5fb00d401c841ea5f7144c3088636a5f316042d752ef89aa4bba901c07324051c6607f81208b97106438c85ca8eef17c43bb52d18be24b4297bc2fb23794bd6047816ea5e7009408e47778c261dda978c3cd0b5946fe8de91bf0b594bbe30e876aa5db16643148508a5d7115420d4c998b3e32628b4c75d0d9a45a264cc35119314ba60b289a682e300a40168170a55318b48114edf81c602a22b6c56d0ea93a4e76f92a91d254b9e0ac9178a593074c96452e58a2616ba64cc3e30785325e2898766992b3264647cc8f0a2232521c1c51b192d0dc61b883830aad4b8e047838aa5c3024405452df8d1a1cd296ec0e301594b1e96382c4a5b70d141825275a4ea0b1296cc6250a113f260148fc8a5af024483852d580c21c441ed52d3938e266c968c61308aa18e2967c15b023d0c66028831900613d7622a8f5ca59b0394836473f8e7e1d72859c54d0aa2155485952cb82aa04ca964c6110afa144c27f90b10c6d1d962f88764a29718248a592c7a3a645ca962c08f015545ce13192c501fa3e048b98286a58b098c8e081c500f207fc08e8286a587081c12f81d30532089c960c6d30dc1470e2e691c2a57f427c060809705894af68ef8135029e0a1a95dc2450b814ae62b185f509d124d616882cf12694ad68e98268a077074c81d92b4a36f15fc2ad88410a3646da959c5112079063e2c680b1031e199a8e9c027005605a28ddd1d30b5d44c62b385fd0a364acc8dd9130a56f146c95b47418ab6143c3a092b4a56f4acc8b38840a0070fdc80152b58a1e40f261dc51b18754ace15086150c6d448e2c79122a0bf195c82f50d38aba434a916c1432459000e0248002a34305148d05171829645c2883c621220d445632791148e0f157c383528b80e645e2157c14d055d43662fb90d8825f01b409751658aee45928a2c62122891db62c1876ca14305149454ff5809a3fd21e2c143078941760ab905c83af07b40eb44d98c2242820d8c4d903614ac61a28480a47b0ec484144ed868613b2919c15f2479079e2629232835b079c0d651bd8ab646f2957c56f239d02de06280b6a55b07f40e2475b82761d6a7d8c6511f614a6606c9298a557055c8bc41538086054a140c33d0501359e06c8d66a1770d148fa4549867a42ea2a0c5410a913e9619e8fa49f3300fc7cc52a98316384a869d0d30cdd4a161339284a54f3eac87b4113828e044a952c6231fad4a8e058858f0cce1e5c3698709045a14e41d0517da2fa0c0a950c7690dba0a62931c30124c60c1294fc33701ae1a0a94ec0e501594a6e1a38480a53302348ba85a301710abe31982aea52f01140a08686a237070c88d81c489e7180c279529581be0ec484852938a860f0a948c5a307814a3e0a68686a51b038c836528b84f2045a944c0e506fa45da915c1892455026e04e809b0aad4a1e0748404a50b099401844ed86ee13b4181405d83660172941c59506a24a062b985569feb05447fa50d78cae435a93fc23324fb03743b7436586960d9293dc601212510ce22386270866111293cc33f063d168632a85a10cea17642ab519380ee464a93bc4d50afa1a0293ac5450cb9436e1318f7c8d67436c1c644eb8f121cec275418f8d66063a939c15120b546e62ad91b88d671acc3cc526f879e49ba938c0e120d949be0588e1c8ecb187422a87648d2b04ec34a526d888204ca935c6890e4e11a2934c0d52015) (q (ReplayFast.packedGroup 6 0x2d34328825f0c2a25f42f887690e364c7c3ba92d105422924854914513e9292622a85f109c6172c2888b3d13862d54595477384be17c432886150d1a1c4c4a5845508320bd43b4877525a20a7c7f9810d263e25f438d8ab50ee62d645a086510c2a097c2f887690e36441c5244b598ca2097c30a897d0be21da438d894b263e1a34389845508323fcc086877525a20a7c17a8ab5167a441c5ac477388aa17c427185cb0a222cf46058b550ee52ad630491290cc2426c14182870a7a17741328675038a12dc4cbc1fd05d9252e1cc8c550732265c4a582c9166d252e4a582c7126d265e30a825f0ca218248498f870cbe2ff46288ab5189d25c64b88996851b0a349934b558b2647925a9c60921252d062b7934e967f185412f8651167e0a8431c87751ad61da23b9c5f1191e4d243b98c8c967b18a48609320965b144c2888b5493872d4c3b98b5a936f2cf43b98b3892fb0e649698b2f138617c4969861504be19446048b41165a43cc165897d0f0e1c5c20c82f5136e15bc7bf860b05a2255a4dbc2d1136d25f684382d112f92cb69698fb91682270c1cc92d30c622cb426984d51ad635cc22684bf18e64abc63d4b2d938615c48948b4118120e642f892d30c2a097c32887690eea4b1c1648f871659302660489c325a64e341678944981330249698c8698132d044e18573073217c496986150c62097c32891291f8211346b587690eea4e1c9634b4187324b4c22a8c5693870e649698b2f0be24b4c30a825f0ca22d043b58c090f0e270a5a0cb411356116c3188399089a35aa604d2d318123ee2606c60b21b930265a089ab08b617c430a865104be1dac3979181263e4b4c8de8c0d1812181c2ba90dc981330248d98c90a37b097c2f886510c2a1a343899181168226ac2bc91bd0c0e31a28dec45b0be21854969825f0ca246f43b98c72a37b4b4c640518187324b4c62b50dd88b64b7a854c6070aea4c2a7dcc9c9059a2b024e1c65b05a215744e14d198092011421642c184be061c1604b4196824b4c16889a896834b4c5a08c8707324b4c30a8c571902301c4d48455237a0b246398b63a7062d3a5a0d2d3190e4b4c1cc8b2f0be2185412f8651090e15e485a91811ae61da43ba92c705922d0422a8b62965f101c62b49e993d2433a27bc57509ed27ce28d938a86cb0bec1b249e98a2242a23c1c07721b90d961e583648e17156c28d91db23a24e2a2bdc07307fd0e6615f93890732164c9bd82e1093605ac2bd82c905a21c2c2468a4125d23b2a385c2bf02d615c457d8ac913e62cbc05881650b72420c6fc457b8af64d5c4d3457b92fe247c4a380b11356116c318857115f616e44a690830542387c68c8e1487330afc7dc83990af612340b582d114820594765457b9f720e644d582c9271218ac57d849b05c22d2456489f3165e081c85883cf01621c2c5a343999f724e2415f849705c21e0c863849b0a7a15ec0b582d126fa17c430a865122524e3c4f481651d96121c1648ac9168e2cbc59382071f62074c2af839893d327a451d92c913e54e3e1648b489f73268c9c48fb91356247c315849b05c225fc4a383cf0162081c858870b13413ee624b82e109361e0c863894712fe247c2bd8fb913414e36969938d270f4b4c2b89386a71b0b44643538b8b020f3c2d65389a5a626a41668ab0a70f44a49c2c2c9169d4e0e2ba9128a703116c3c5867d1fc33f84255470b8b1e16642849321039a0c2c116839f0dab1c2c36a50a9a1521b6a9bfd0cf23ba4aca858c6150a264d1c85886daa6fb31fc5208c79183e2c147dcc0b1268e081c0e98fb896b3293c2898a50965b2d642e58b2c981b17c428d85cb18192d8e5b18b590ee7134c3b991daa6f7125c8e6514781e2451a4b8c971156a2652181c2ef06054de6614812714554c1e22b8c28a5a74dc498392d2a6ef16541e053758afe16b29b9c0cd1fbd15b62c5856c8ad315a42b18976a243158c8904fcd8b2a3f32390c1410e414dc61689356988b31149598af4a6db152c1c753678c121982983d367260e2a641668986a60f3e1c12f9307154e097c98382cd133d4d9e9b3936d15554dbe0b28a3ca6db0b344d151db8bde476a9b3c665057e4d9c171536b8b163de29b4ca41024e31524aac95514e20b2449f4955858e0b344aa4fd987e23f629a5c59526954d9e2b8901ea6cb05944ea4aef8b1a2bba9b1c07505d94d869af8161099501d603a807305793f662b98fd8a6bf132c94d84cca6bb05f46d54aef8b162bba94fc5af0b5a4a7c31a535b9f460bb29acc3f10b814d5e1678938a6ab0944171531b98aa4d5c5a652d3955e0b344d345cb89a60bec2e550c9892a432289dc24722754b1e2f8863112ae0a849694f838c1631a62f8931a98c326ac5c3429b85420a6a55ac5f109a62ad24d5c9ab18c20b7c634476d8a26074c3b64c61a66a267457d935917ad2bee30491291f061982559c10d050526ae57d89ab156615142b8857518c2182413192c695672bec894899d16860b4c55249ab95f64d545eb89ab22524d6a4d5c25f0aea2acc16689aaa6b72f5c4ce935985922d0a9abc2a125a14d5657d85710cca407c171513185a22f5a57dcc67266a0b7430a85f115f645348988792a66b2f5c99a8c668e6f4acc39b900ca69b007c9a65353848a44ea9a8c105026d46f62f882fb2379090e2a58242a24f) (ReplayFast.packedGroup 6 0x182462e8aaf0406219c9598a41183e31e487b8591039d219e1ee886691630f743048b050f2e0f741ef8ab90c1216343a78c7f0ab6146c2d78247155d22be2c891e4912f1e1c867422b8b224aa428381cd0455219e3048b908f3305240d18fdd055118161ef860907ba12be969895f08c70b3453e434da5a6257a18cc3dd045f182461a41cf848a135a069c22f05ba0f7c30280d307ba183c3048af5039e058c18c834d031d0c662e6860907be183c06983dd15ea44b43ca871d0f2e1d1455c8b7d188a304c2cd8b7d0a0e44cc1858318839f0f7c302822f01a60f743048af5225a1e5c3a28ab916fa311430784d30baa17341628269153e153410685671ede073c1a6c199131d0c66614937903a3115c21741cf8a0e0c2c5be8af5225a1e6433e88af116222cc30784ad095e118422b8463185244d418c8c1301de0f44951834d069e073c0e843dd87be183c55c85eb2241034e1ef860f157217ac89083df0c0a034c117860905ba257c56881990b1a3de2152c60f1082459c8ed40d3845e034c302422b86164a8a069c3df0c1e116c39887950e722ae436d85110f2619e464787990cfa18242568199137a173430483df0bd6116c3078ab90e621e5439c91db0f2619e464786db0f3219f425584ad03320b7406a8717167618e415285230a421e5c369873b224e09bc1ee894701a6073481189c081a702c42c592a320a608ac024820301a50f7659d88670d0a0f7434f82fb23961084205811090cf232489a8896845f18141ef860f157218242e688670e624b4c3ca87930f321ce433c867d16b2116c8938c8f0db6476c5f88bd30a222f6c2c89023226a141c0e68bbb06164a8c571825109563dc41e4822f0b792d661ef88670e621e4c33c92d3157218248678bca90cf2ae451587930cf2433c433860916f9219e51587990cfa1e4c33c87951572323c1ef8ab90e72183c36d85230a4217ac22d86390e2e18241378b3b10ce2ce2515cc5b07bd18161ef860f0cd62ae430487930cf218146478a408c0b433c51543df98122ae45ac83df0c0a433c3c08f6b1fde2e3a1efc3df05ba30245ac8ab9219e1e047b58605188d266630c89988cdb19ec3364c8f8ac646ba62ecfd907e215cc30585d10b9e1654941904704aa42cc14092d70e45311e5c78fd116050f7e3028bde832b06541ef4a4d8a1e293261fc45318b930f630d8b8e981b15fc3364b59981a18145ef82df16b130ee2878766981b181460482d113493026302860919050646093819097fb143c7a04bad81d60ffa5afc0f302863e825acc60519092d06307914c9573182c55c8aa705b2267a59fc55d235d2cf602480470a012cee01a803908412ce625684ab029203542324b2d87924c62595c6110aba144c8f04af18aba4c0c8ee865a957318243058c70956b16042c18af0954730f462385111881293e61d8c3e9493258c4fac19b12b5270e289850f192526de7b5866a9363180c2c9862309e126ae1388840932b167c1de497d877a25c61a0832089e315bc921905109e216e47f6864292a738940c58ea6929700ac7f2476984b617fc3b4493d85f63d22117c5710ae62eb20dcc1f9037208bc0ed46c98be21574977877687431c241d046ab8d561b248c74937810602ca32ec6010cb910567958e51082a3c92496cee31dd21054723477382ae046a397c0ab258a0834162472b804a01cc08f44d78ae6135a157c1f5055d04be032812e8a03185c28047238ae64c9238fc5fb1ed109ce2f982728df700dc391457b8ae616ea2b4c56506c914c633f871e89af0fc42df4399858e2b02146c07b0af507860b28ec883370e640cd840713260b34550419b833607844be85f10c2a097c328828d0f0e1c7487c856908aa0b2c59e82d112a50a361689119059624b20cdc5f10c2a194412f81e121e619644be83990c620a344d5844d08b61cbc26a853109ae359432d84930f0e1e2c1ae87170e3a1ce433e92fd08321b6c31c82f5066a0a9415182fd0df61be43958529223a1dcc68c8b3d0d0a26c40cd83d909611dce16889948e5f17c432890f30ed61e1c16891190cb61564606893c851b07844be83990be2185412f84a7051a14c432d87870e2e1c7439c92fd1ae615a422a8d1925a21ddc6b58419054a0a8c26084bf066a341c6b082d124d115a60f0839905a2264a146c5f10ca243cc3b5868d0f0e1c4c16891190cb6156449b8f830aba15a45aa89b283c30e64318828d0ee61cbc14684d512fa0e646b981e118aa11546b584b3218e2d7c16489bc83c30a344be8d7309aa134c1cc8631129611546b584b305c2431c635897100f205840aa81e11a8633a41498d2892e34ac484b494b851a134c1cc8f87189d1cbe14683990c621cbc3b9c9ab089a116c6b5472f851a13544be83990c2a097c6b9872f08aa35ac25990c70ee626f45278165024e33fc83f8ce88ee713542698f8713620b3455c472f98aa134c3288609090e3e1c32f8971059a2a8a146c97d073217c430a863104be19443b4868d0eea1c4c3b989ab089a116c36d863908320a844a5828d263617c43b487750db6116c38d876b0e5e42a459e89b70b2615c47f049b7965a270a146c2f50c2a097c3288b3f212e2ce44db851109ca2cec1468f0492970e643b989ab08b618c42268afb091a3d7a3b9c25f0be2194430a87690eea252c96882a10ee6)))) (q (q (ReplayFast.packedGroup 6 0x17ac13781bb18c206bc1488c78835f034c0dd83df0422318455c86090a22171c52081af134d06ee0dd80130c12173417c836520f6307a1b2c3df01a6184c2f5821108aa2ae428886350eea19e489742f9a0f630620ddc3df0422034c22a84070c26004c55c85eb04de104c1488c610376263c17c871d0e7210a48ed830b217226f45aa8c7485f3225c20942f785be2f82148c4070c2611543268563191e43cc3c487870f161cec38b871d0e7219f41308b3b1a3210ac3bb92d10a460a4459c40d387be2ae410882f918c2104c64780d303361e2438185630836004c25589bd06ca126c17b44ab87be2ae410882f918c2104c64787870e72073c069861523b6066c00984ab09630b7c5ee44ab8ae6164c9c042f785be2eca069c2f701a62d9a17bcab907be084417c8c610826171c20d82f7171644d45b842f787be084417c8c6108262ae464782f70ac6081c15f878b0cfa1e243a786d30e06073c009856913e626f45c685730b260d3c87b8b2d0955104e1ef82110026182420942f988360bdc108801307be18249bd849705be431c25882f91722066c5ed876d151912c610883df0962066c26cc2d112b512c655c83df05ee106c009849705be431c5ed937f16cd106e069821108360f7a22fce151d2a062c770441b979e066c5bf441385be2f840cd8b908813066c5c6434f9412066c4ff42f99736066c5f842f78422004c1ef82e1159a066c16f8ad884c30be429084e6845f164c7ed421181a62f0449a822e8377184c18885871191034e16f801381a6004c61b41b18b02182a009c0d30c12004c64341af83321ddc3bd914280272ae486783df002618545b6401389b2106c55c8563036217ac3c4873b09ce0bdc17c92b9006e0f7c3c387390eee1d3c3c084b10c9a034c269826f0c6a18dc36d81cf08be104c30290f3035e06ec2048fbd0b5a035c130801307b6084438688cb0d0d09862b185ad0c0a001c13092610dd222c2108c3db0b9e1c3486489050d0d004e31a845f0c9a239c2d680d7006e4a7c34580130d8a0d3c0df82110d01173e1ed889911f110260dd84d90f0e1ce431e85ce837706ec204463d87be066c0d8877701a6160c31e86fb226a2bd416e8af88df72f6c16e8b0a8c7b160455a82dd1779173e0dd81b10bd613641ef87870e7218d40e7841b0eee034c2e7858116ee2e148648b988b9f034c5ce44d98376034c26c857d190113662f5864d15720f7c3c3873903621e2439d85630c22139c31a841321e6117c26c82f90e9e1d140dd80d309fe0a3c2e785ad1901173e1ef861103621e243a284ff0f0e1ce42f58ab90e76136430292b901a609bc37d80d71f7a2e722e3c61113d106ee57781bb083706c40698ab9219e1e2439d871f180d0c660da820e837706c40698ab90c1217ac64385630b8e034c3048c87037615542a6857303620f7c55c85eb05ea106c1f883190b7d171e8b790ce885b12347b241bb95de034c2ea81bb058a0d4e4d482d117c506ee55c8aef0ac617ac30483df01a606c42e383f10ae6433c3c487870e761ce495c84e703760bd4472835301fa0a0c14f842c86a741248e9816906a64b8a216c1b101a60f7c2f5842d0c6d171e643841b839e31842b191af0f121e1c39d87170e724ae436d863d0376171c14f8ab3083517261b685b88963219c38f442d8c2a2e4a210d0cf157106c61ef8ab90a36034c6408ab907be14440698c7b07be034c21081b1153e2f8a0d8c421036226f457780d307be2ae42169135136e315a216caef036226f455c85cd204607342b1864d01a6134c16e8b071842290c8918203156110860698c36881716e42dd80eb07f906c655c8aef0ac60f7c28880d30362173c61b8c7b0b2246bc3c5867d0ae647942dc8c61039e0f242584319a3e60c62204c0d3190106c655c83df0a36034c64083df16da18544578ab915de158c32685230a22148406984d30bd617344738c3711c631ec0e7819b204646bc5f181cd0f121e1c3c682dd0da61c5c39c8b0700ba18e4216829f0292315c1419135021a308420d84210b1e1724204840b09ca2ac43c88203069e06c40098683018e08b25b6c0d3172522be5b688af0b9f034c1ef8ab90a36320218cc5d10b9e0c625b6cab907be14440698c7a96b32e740cd8bf296133ba40c18dce95eb2f540cd8b8495df18240698c8695d7368c0c08d8a885b1934110840707be184c22a80d3157217ac2e690cf21e61e1c38b871d0e724bac96891db021a0a7c141805d0a16408c1858b9d052210b254fc19b172526f64de83df17f22e8c515c19b16d526f606982df180d26de22a898f85f642dc85e90d8919314448ea48b385ba2c1244bc897157122c630282a890cf406485b472997864b4c5bd460b8a364bc2302c52303de4ae2257c9b70e690f762578be08633155c865838a839f116c63040d387ba181430480d317c228ac16e88b081a70f74302860917c20f7c069831918c20f74307860905ba182c62e8aef0cce2c140e787968c170b741ee8609160a0c6455c860907be034c63083dd05ba219c60282fb0b22183c30585cd0b1a199c3ca87290a0e0a047a38f451e6612d417285c090cf0f741ef860f1572182458486670f2e1d144338aeb16da4acc605486787be183c1ee86091612199c3cb873b06322ae48068c78839f0c641ef80d318c21d1436983dd1572) (q (ReplayFast.packedGroup 6 0x3402463c39319a233141f083970b5632cc66580dd212120e65bd8d4c8deb35d46a68ab3156a0704609824b1672052c26d84df006a1a1c35c8695242232ba34acb3902fe068a002c24b1672052c14f8d4d1566010426d84df23ea0c1c034807b07024854233868500c2175c38883db1a9e32a432387bf19ee05fc0519265000a32ec213877b19c1191e0ba924888cf00d401b80331816326a125c9f3180902360618b5d242a023492841df9a9a136c1408b391a9a35d45598d5f01aa482c0a58ab509b6137c6aa804903be32b4019824b0d0a01842eb871123ea0c1c03b835d014649941ed8081197e0e4c05d41df9a9a2dec6ba41c19a9a35d426d84df03be070423392111959119e6a68d7503be07042ec85d10c8e2ce45fd8ab3156a136c26f830705020d741c08ca7195632a465280490c6612a406a846716c2326c01a883888cf329c0248cab0bb2178c2258c9d084e231c93541df89b613840f281df03ea07c40e28d1083bf079426e84e11a8207ac0ef8d268383119c59c8bfb1a9a35d45598ab50382092c59c80cd0066353426d828124ba3552125cb391a9a05fc0ba8cd5165633f20e0cb391a9a0704125817f02ea33345958cf0849735346ba8ab30382119c59c80cd00662fec55a8b6f24ba34ea0e0c4671672033401985d90ba2191c5fd8d4d1aea2acc55a84db09be1a541258cd323ea0c1c140807b06ba35448bc918319f61a440ba81c084972ce406680331a9a136c31986f502ea0a0455984db09be47d4183807b06ba1efc41c804904962d84667483989b61374030871107c231dc2878c6e8f7f33448bc8cf68deb18cc37a8b388d2b119c59c80cd006617642e8864717f635346ba8ab3156a05fc5b786950c661bd63df900a8d2b1a546a8446796722fec6a68d7515662ad426d920b181248242338d3f0d2a0a046a8469583ea2ce40bf80cd0066353402491830d2200cc342869f09b6138426f91f5060e01f41ae80a3001204440e2883888cf2ce46a68d751566482c604920902fe357425380cd006617642e8864717f62ad402085e309ba12a469e863303ea303c6098d4f0092460c34280610d221a7c37a846708a62e2c8fa8cbb00d201f43bd91ff089627a462c44678a8e153c34a846719c2108c026877b07821272609cb6f1a99303e59c817f1a9a35d455980cd2452303c5b78d4e981f021401984db09be460c3488bf30145302659c80cd00662fec6a68d751566136c26f91f5060e0a0403d835d22f248a4042817501461a4460491831aa212a46a74c09981207d491341c1814649940428cbd038233ea605cca3241e3292604c1f503e234f49078d12980b01240238d2297f7052c0a48d3e97ef0624980922a96bb03549124b5b9ad2339c6aa4b5789ba2d5c5ae8b0b0a362d6a5f9c35d060d2f5625b8d7a96ab13145aa4b5d89ba2d745ab4bc38b7226fa5dec55b237d2e7609d9146973317d44604b938d2602825c5c4db09be0c1c6ad835d070249946544b85865a4a3a20fc407083d2df658a8b31059e29a25bdc4db09be48425bbcd4518fa1e366bf878d1ac52dbe26d828096db151c29f85b896732ce46bd4b5581d22cee0af81a89673353468491f500ee01ec9188d74965b03840d44b2b81fa47d403d811c95df17642f1804d00a2112a360cbdb17a20c445dc426181ca0df405641c180962bba0d7c4e109be00ec0d7400f810a033c05040078d721b9c35b86c10d3e051401a81ef04f2428408882b10552001c00780f701ea18542f88687037e070434685670e6a098218ac3930625075e11b90ac8023075c27d801106292c960469070957715fc2c28aba961714442878c7c960f400414e4af985422a2a57acaf5030e062465a4af599ba063465c4aef807a138426f809501fa00c2521d3151485232e35a819c8733232c5fb839916c924d649a89449573187c2c492c293d327a46a74ab5956a0cec19c8d58956b45ac6b44ab389b6137c7b649e99abe13ec69245f593d235fa275c5630bea13ac86749f389ba13848fd49e99a5613ec6ab49bd9afe35342728d1c936f2dbc5fd8c0f03362eba4c7c935158225141688a8e926b24d45fb82d912d524d616782cd139124160719239014d23e619b83e091332264473c17f02ea3312465d01105aa0b3c59248c98a8e14fc2df48b1a3fa335a457ccdb196e062c6774899a06e331a44bc5d90ba21912433c03703de402a41cc2791a291f0e68e8d35043232ba3c6c5ab1a691e2e26d84e125591df668b84e51a911dee0818fc48eef0d1c20146fba61a1f12365c46f227d1b162a2854d0b751a061a39003090914063348fc70a0119f66308c648c7b3bac7af84a91ead182e29e92928c131f0c16988428c0b0b5416c87a48b9f073c31c45cb8bda2caa2e3cf591ea60e5c71243c78b3e0d441e345878c221df22b4c58b1071148e2cc86290d9514868308ef089cf0d041a383bc895700b418e444f83f6076a215c04d00a2113a214c21f01410e8e19f8f9d07fe0e8c2ab442180a2497a20dc10f1cd9104e1bd855687bf17ec2e5422d9fce4b04116419184be0642108c61d04210d967ee81a285f3004c02e81db03f60a12148d1d3039108462c38fb4837704849009158835f023c01840d3839e322c2298c5e802706bc1ef821101a6004c2cc85cd217e108420941af87be08440698ab90c12) (ReplayFast.packedGroup 6 0x13dc467401589ee005447a821900de01b4035807109ee05b416f8858802b204c00a88dc817b00ec02088c6802b227c10c80150f8a02f48f586f5108902f610c87c5007a00ec02089070a3602f43048e59030a370a05ec219007a471424386fb1cd100564c4806b007a00ec037822516a647ac12b80150b920bec28d87f10f52091c72781851b7100560358225131201bc8f5825700e213dc0368041002a120455a84e5117100564c4806b002a0064020806f0936125c05e90c703ba1eac7898f230446385a112c38f05f608943e487b0844b0bec2b2835d131201ac01e803b002a0064020806f00e213a424d8497017a0ffc86381dd0f561c7c72c8d4b1b86385c7a08f130e6a1eec3db835f044a49da3d5c51b0a2223f2274c07105f601b401e8041090213a428d87bb0f7a230a274c2fb204d139622a8f42871f13dc036807109d20e3c24087ab1672208441584871eb90e3e4c4806b007a0054315849b092e02f433a838f1112139443f851b1bc202c43eb438f8a9614f401d8041090e0e3a3d5c4e9007a1f9446187ab110a146c08784871cd11f96038806d090213a422a8fc1007a2224272851b1cc913a627488868f93227c036803d008201c49bd882f090222e408787bd88aa39523bdc5710b2616ea18ed0c7092e0c7428346098432222c17d88b48b9322ac17d888889d3121c81c44e596f6220a10cc7f50b9208643e487ff0c02204c30484e90ef61ff42ad87bd0fd6163401e803b008209ec7ba8d931cb615e427287f10fca0d848d847f58f9200f401d803f1c9236c40c287a08f931f243de47eb907a091c3f347bd8c1213a4035898900de095c01d803f0f7a1f9c3dfcef9043a36ea3dec06b0c1226240378257007a00fc77c827b1ca11dee035898900de095c27b803f11e21fe441b82470fea3be210cc4e90b9213dc3048813131201b4035803b007e01bc318877b057a095c10c88f10ff220dc12382a11dea08746da42198c12204c2f782190f7a091c95b87e68f7b01bc0368631057a00ec01f883d0ffa06f4150821b1b5908660358609131201bc12b88131fa21e5439c806d0c620af430791b7107a1ff415082188ef7214c409858d09d2183c03786090f7a01ac4c482570f7e1fac3bd47f5807a00ec10e827b1b111fae01d803f0bde156c28d8ef7237636e413a88388f7f182442f47bd8c12217c40982470fd513a630488130b1a214c01e803f17fa0a0c14f87bd0c1e13a442f877b0fd617bc2ad851b048e46ea274c6091026214c96988770fde13a43df47bd97fa41043ff87bd10f1182630487f50f9300ec01f90688c1318242e491e323d618de036806f0f920af431b481d807a00ec01f8e49043a364a3e4c03d007e09d413b8e488c6f00f401f8efd04f6394a304c5c923c647ac27b88130fea080c2c68837107e209c40e8fd10f2e1b4c3a2822925661f24058883b224e20942c8913310551726429803d007e1724421801305063e0443282b710f64b4c48445c990a61fd41378608843317bc01f82191dea139431b440b8b92102a3f2c98918121f92609c5f721a5303e08792ea98170f4c7ab48139312204a604cfd10fd521be2c8930890a721bc4294c05807a00fc8228ff697fb00f401f80131f0121be437882f05aa1fd2437cbfd180a0b3c009803d007e3e044374c05802600f401f87ff25a63e043f74bfda036098c3fa82cf10dd2ace12d8ab297f71b5c5c5c67b23691ede3db810f10752dee3d4810f1041262616e898910dd2dbe00990c493131fd44c4806d00d601bc03882cd058e1e924c4d04113112d7640084f70ff11eee41e810f0f75228e2bf85ae90b3228c42c819b10e91816036806b00de01c430247bd859a1ef210cc03b007e010477d8dbd04323c7a59cc8370a3620f2595c03b0082375c7a483611eb5262646e898910a64b4c16e886e91db144c4764ab591ae146c4674ab389a63ffa4f9c18d1cfd27a6259867493130b8447248c785f6027c6db4839843a1f9a3dfc87509ee21ea3bdc85909ee2192308c6110a261b6a388c3cd17f91c0617d8f728deb0b4c40144f78c0e13da181c33d06051a568ae8013246d19f60c3813d2409191e7fd819c89bf19f44c44467889a3d7a1e2c15f062b13040d4424b82ae06a20efc237017107560ea8128800b353485d800483af0cac34441c1865e1a22030c1170d3e48fa002c00503ca070426d84e1038a0182046c0dd03ad01864f98d0e800b07046a68d7515662ad459c84db09be00146ac806124220564655917919f648d45b08ce280c300146098d5100c22ce46a68d751566356406a8d6909b6137c9108cd3006a460c35c830707021a5465540619a9a35d45598b3903264672002cd4d1aea2acc59c808d167200140e08d4d1aea2acc55a8c130496077c0a584db09be119c01a868500c2175c34f8701060e35346ba8ab318262ce42548d4f1aba129c0a580410bb2178c1ae8381195205fc60780a324ca00240068cbb078a012c3bd845308960c5424e44679672001425481c11a9a35d45598ab51826092c0a5829f09b6137c904921102b20c1c3df846719520d7434285d70c8d00166a684db09be2fcc6a68d7515662ce40468d751a9a2acc55a81c103be304c002824b1672052c14f86f51072119c657868500c2175c3888647118e333c9738cf2918f2acc463815922f2))) (q (q (ReplayFast.packedGroup 6 0x7dc98242ff8ae216fa14bc5ef0db218ea11dc11f0056070a108c2930cf9051e05580ad004a44da02ccd991b9e109c6e440578bf646e202ac1271f9e19ba029c0e304ad000641288df11b613ac00088e311a200e40028655238e0b8431180530c061904321845108ee11bc15b90ed0646015402c82df00ad016601a8059111a203c428831103a6392a02cc61d0c9a135401c80350bee101c20e87130d1a0164426825b1045016601a83111cb9014e17091c70c9a016444a8815114222f42fb84070c3a0c4402991090c9220d414f885704b64a8202cd11f106a0b7c165887280af20a4165886a80ab03fc96740018002224446d84eb119a227411d88d511a2185c36b87950e2e17dc413400189d600044664053807200d4228846f117a101c7d787150839000646d882d20de000442887950e2e107a000c8d111b620b418885850c2e41bc3cb874509fa1e5438e87090a0220ac30184eb006600d4108800100a6051c02a88810f3a15dc17f91651efe372472e83790f763d342d58f27049a203a02ac71d080e0a5c98b4053894e016402b852d0e661c9c02a81270fbd000646d88d10622161430b906f0f2e1d1427e839309d6129c000805300b2015c01985a520d615bc80f852d0efe1d246e486971ace0e7c0598e1a885f0a7c3244297852e10c21cfc6170cd60c442c2861709aa014c02c80570f2e1e5438487450e3a13f429686f70e661c343938055024e1fa44048203016215b41f0839e80ab015402c8431085e101c235482d916e20ae237862720a1107e2fb8039006a107a275c82509d6237a413c039006a1ebc16b841f116e447c41644eb806e00e427548258fe61ebc16982cd105a1fbc43648218526454240fc0fd02cd1a0613b91a0802b00543404421802a108240ec0151361170e00a85c2903700547e64813802a400a405c0151fe9201e00a9284900700548f34801802a47a23ffc01520bd093600a824c8ffb005480a47f9802a3fc2018c015006101fe00a807e8feb195c0b5421183a60842336d03f1ef90d6e04e835a842308447e3906e8a6f14d429b866d0cb51fc600a83471fd504a609f81288fdf4e0c8a541d78092075a278c4f100b913d60af84f48cfb03e433e47eb80922e122b2c565261d06c62ad81b08e53318439445df8bbe07720a3c3cd028d1f9e0a881a88fcb17b4578411182760442302c0f30c09077e06e81de8faf031449b47c98026438a3e2c01321ad0a1600982848517004c145428780260a1a3dec0451d4d1eee0ac815b0c911ede00991728f63026c0b447ab8afa40ea3d4c01325791e968fa8f948adb193c2b647a18be64ada39ac0132381044607881108e3f03f47f141d781aa075a388c2d905aa255a37fcea31c42062c77546fb9d46063471046f5831237b2365c1871d451a6e031801d014d1a562e685d3089519760a581490c7118de7128fbb1d4d165e59f867b268913c600a85971f1218948fb8f99002613c2308c15b21561844313847c8c23056c8c2460987760edc2ab460582f6488a144c0130511172621b90ee85e70bcc0e78c6508a628ca179ca251442115c51440198ae621bc81a84dd0a8240bc8e7801903720bcc8f7400f843605f400745b3802a3e1227bd059017e02ec20183fd012e165c94044f59faa120a274c0c717ed13966e08dd70c66373a189c69b0dfe02d4006831287df0cc401c80d502921a121cdc033018a1a0a1c7c0cd01aa372a18ec581079e144c30891d10b650896307861718ed08662f685f7186507760ad869482db184c22b91da828f0d2c2c0839a8257060491140bd828e03542548181117d01be0098267051501b60a0812a80d70f4c1e68bb4808315bc279403b802a013480b401b80260b94141828703fa06dc0e240198ae616441f785b8802b006400a82cf003205b400a401980320054867803a8033006c42380bd10f22624405821910fa01bc00c81db00761e243a292b3007f4bb45ed403b803600ec009803f008201ac27a887480d701b403587f882db0b443d040bda08200ea038c0130c8501b6167801480d700fc020803b002613d201ec5550715005600a88e080370b7c00d403b802a086401d803d108a210c3f382df059e207a01ec015043200f4485880105be0b1c43d403d8432301416a87ef05be200a01dc6370fce00543028842802b00f401f8015208a01ac00a91e3131201bc12b831d100e1f9c3f58224802b0c7400a806d007a01c401d816d106620fc24280bd104d05b601d881d0036196401e91eb0ffe2d740ee87ab1cdd00ee00d801509ee01ac038838f23d6471420281dd11ba00ec3d5816d11e100ee01d8dd7165606143d4438f863a0054036806b007601bc0388833107e1214413845b1b9e06143d2431d863a09bc31b431d8c023dd43308579002a122a112c03b007e1efa0eec989003201bc0ed92ec82db1eac47640bd88b6399a00dc21911c9005610c88e5002a006c2b8865d0c02188c9528593096a12cc7fc85be803705b400a927b043201ac00d8071017a22d444188ab0c4641ec0ee888f07fe229c18f83cd0a1e1b2c7a58311113502f60b6801524f608644c4806b00de089440d888b120e1f144018257048e02f2112c0150c4641ec4498071002a188c0ee806b24f641ec1ff816d0082221c46b88d305f61c420eed07b003601c42cc831c82db) (ReplayFast.packedGroup 6 0x52492048518092214243ec87d1c5204fc71e4845908a388a190c3211329227676681871d4922462d5889086af0efc1a08356912b225452385131489226e1a883c0912b146c526489381aa011409e926124ad224676181871d390d5e2cf83c3077e0d5c190488f81aa0ce4805488d80720354446488b808a222a436c14310d917a604d8030836f06dc0e484e10bd12236198900a842f085c55346a584ee1a921cdc39b0d2e02da445c049008e3a1a444d19b0dc5221e02781f900fd22167088ebb031a3a3a441cedd1c22062c74748819dba061c747487f806a484a41dc1f51075219e4338c6490d70354435487d828a050c09d8e788ab3012c2ac487b831a3762156c293055921e643c8f5b065e3d3243cc33906563d5243bc1fd04020a0a349c69d0d461a5c3499245079a4992008c32f002121d67598e07031a3a02439ce1d03163a7a436c149027a38aa435c0c71c39219e2898c8880c3050c03048658526119242fcec51dce061c74f46a5828a1a94158433d80a20cf403f4859831639ca42bc1430339214e28d850f157921460218de6909b03c409648479d52062c713484583163a92421c18b1c5d20fe0c58d96816b02d434b88ca838301240e0483d847e017241dc33b243520e60728404906f110409b4835884e2302419c15f249920be29f854f071520b606886830d0e1a5c34892450796028a2d1c5a305c507a60f481eb03ea07cc78641e99e2207a479041b383663e8a414c27705b520961bf80a8816706747fe80b29047052443347bf83ea4c423ddc4b506f614b23acc1f903b51abe35782a880ab186402a42238306361a004c223001117f63ac85fd030e37ba3acceb10bfa38123a8ce11072e3c9a3a0d0690f7d08b60e9831104591c660e987e48dc3098c4b14539a1fa3f421d0c0fd220508b6058858f1fce08b437085390741045609f80f104ee045236cc54f0a8e0f02312c03522f5004636386b1002118760af847c8bfb06244f945fb80f2318a2f7c5fb0bfe2542092c1251c06061c0c58df68b3712a476245098a123b3a2b2c4a91cc5156606e807e8a1328dc5eb816513390c0e7708f3909523cda148c3510b360f020fdce6d02e63bba02bcf8703f6015c181805703f60b4c02b81fb037a17f43008f750a7a478c4d182c712c6161416e894712b61d047e889a10bde1e5a02bc1fb0522015c3dd86011eea151429f8f87210219848f18653154e17f42ac8aa5153224e417d810f0a12177430686230c4e18941628ab115422aa455d86d90c9e475c33345099ef61c6428484b71cad15660fd8f87154e478c55582910c023dd42ac83d30aca161454282c912711596606861d0f2e11443a793750a1e19043128aa88a133dec38c8e3302ee38fa0fdc7bb14da015c3dd86011eea151429e8f8723c62d145a4856504d20b1416e8b0f0bba2b240fd824704061eac2848b468acb1eec411894c85231eec30090810eb225ca02bc7bb0c0219847c39081258a015c98e923b052215942608b2714da2d14599894d05f6027c57545658522015c22887bb0c0242048f18b43164e2d241e985650c3b100460642918c02198402b923b21024b147ba85430a7a478c1488751098212fc259861d105225cc49c8727011a0f0c4bf83cd13451d463a8882485231eec7c38290904b2a94169899c836f06dc0e446d984ba1b623a8c6012102129c245866080af015c412860102d6161433286410c4e127a02bc0570acb16140b5405780ae1804412866520421292183c3cd0ac9015e3008661104a12dc7c387bb0c923e4c84092c51eea14f48f1849502d63f242c283070ea220ac02b8b3305a6261a02bc82d00ae2c9c1698972905b2d14181c2d3133d015e02b899305a62cda02bc2fb0afe18642038fc30f2e1e5439d871d1ee6015c1818b469057084c51e4751954e24e43a88a6c904b20943008f870f76192415c81cb1f26420496282e7127229b4414c8291b5e09ec6c74829830a060c72248258c023e1c3dd86490572072c84092c51049209e16e816a904b0b9439347518eb22a6417d875090472c6c40ac2cd14d9203e8cb8f5890130f4c1e589828fd305f46ea47df935a25d41e6898086cb0d9415847bb856e18047ba853f1f0e198432987df050e1eec32447df8bba41d23ddc79d245e07740ad802b0c4e071432e807d098211f23cec2b723860a0c0ee90fe8eb32a4c1698b268ea3043c6c581831c7d1cce03b807d04ad1c9e8348f2e80d701ac5d48be480d701ac5d283cf17411c5675d8ec50b563b4214cc61b05311c3603e807908f91b6658d825b16cd1aae11e90590aad1a66009826324e919d60cc8f7884cb09940e243f7834a0fdc23b84c50b850fde0d3880307ee47b227ec1cd0ea1109630987430e7244ac27e84250c6919760e282b3132d16163f785848c77122c99e45cf8be2173a2c2c2df0b0a2d3a30ece6104f63c0230bc2a10c2a18e20fdc1fb03b517be31286d30bde14220fdc1fb0c8517be0e687588b0b0b7c2c282d31351161616f8ab08adb198433185d5229114b603d90e48a0315c42c985b889d70a1413281da88d703c4911444581aa18e431a865d21a910c652e8a91016227420eac4db0c0617a2004c1e90d561a6405980090016075220fc1fd0509107631286030c850c0e31290c285e30c0c178931d08890e7e29e867483ef)) (q (ReplayFast.packedGroup 6 0x4d8425393290eee1d94422845f1dde14540fa88e720150e260af923307121202461c4cd07c6420a3bbc0350066364a1ded0ef06aa0b8400b90c70caa16943bb8f970b3e176446988c301ba49f405c8543005225c41de85fb2535145629285151375230e1aa87771f2e177446982e5050e431c00b82e111860b7c2e685a506ae1f7c994866102d620ca469c5a5002e234c29683550eee1f7c86382e111864d8417648d386aa431c00b82e10eee3e5c2ec859f0caa0d5c46688d28f4f464c3d348c38b3e48cc1ab80db017200a41ac897c8eef005c3bb85a5117f0b8403c88cd04ad227686385c70b96419c2fe477786aa431c17080170b4a113446680bf113a22fc3ef8776917f4d7c98984cc913b005c37a4845908a3bb237ad23309eb1bd427a485390a62a9a448c89d1dd914b61a3852c8eef1ddc4ed87648b97287c50e85cb1435034606780d11e511f7e1a384bf0a591dde4f988da802f005c15b801703cf004c8c5413383de07ac779401786aa3edc00b891905be169484481e70eee04cc3ef816b044603b62fe891e802f16941aa8fb72112079c3bb83450fbe0bb40b0847d05be04cc84586230caa005c1f980ed11b6427c44889f3123d005e1a28161002d20ce2fe88e28eef152c29e88e5071612fc3ab87768267188c32a8155026600b4083810513a11f7e2a5853d0fbe1d5c41988c28fbf130426291888db3060c0c08d9287ff12fc1fd41e7a0ce0d547db85a507fe18040f386d90fbe11dc5d68491099922e60a181491ca51f7e0f3835507fe18047db85a507f6122446082df11ea1f7c47190ef117d1b660f383ff06aa18047db908b0db243bc24888c1099a247c84181248db316941fd86d883cf0ba41aa8fb703ce22e437ac4c112110ffe02b83fe8bfb17f476743ff892225b423c847706aa42242a38fb70c4616945198223099a0ffc06f86f494670d54844896d08f2151c8458fb70c4619548a98a328deb19548d486f4946746a451486fb123d28a67658e6b02f2374a4b6c355211214f48458fb70b4a1d5c1fd8f75092643bc8ad80bf12d9231e4638eda94431f140b549f99d3e3c541498f3687130d141c44847908e3bc24f9c93702fe242a4edc8db108e220c2d5854e93a3075496d49c385263c62473c0c7019a3612439ce1903163a5a365c17f1b750d5683383548a9f21cc77343558d96239c25c84b306aa19c432a854f03b926c67708e8105263b6248dc0230ff91046493891b1226066c48a426d91c21d9200bc63f057216cc00b8023082209b49314355a1de239c25d84b306aa238424c917513690d5687788e70d9612e42598389068a126425d835505c203044d849b590ea247a473c5a50e1a1d5c473834708fa18740b082e104ae0bb24d8c8c10de926b609d81451d2926564fc89cb059e27c2473c70d05c21d5c2d28257089a015c246890891bf236c38a88df02e6239a4c1c5fb05d922be57a88ae922f1d04486490785ce190a47ece39030a367a478c13d02923a52476cea91d1e16ac74f48e58a7a4db2004cf291e2a3cdc74f8e1d019204fc00448d1856e0a1242cc8ed11a2062442c48d19bea061c6f448b980ae1b6624489088d971b2c25984b91eae26543658499097212cc36c88b911e2246448348b991a23d5a36cc6cb0966260a365c44d0d96015c24946cb8b4a1d5c47e89950db21b2c48b46d9893a113431185a50eae23f44ca8655117a0da405486d9004a077496588b911c9265625d915a93133874762818d1d3d260e25d89748df71bec76549819d9605f46e9496d917a25b24baceeb02ee3b2a4b6c125122f245c605892092af00a44b8495191b61c540c3885f110216ac7544895912a3d9a49bcdbb1bae16ac6e5490b9216394248cc2371f1514b62968482921739bc2d58e6292133d5c478cf2d0b563d9a43ac87511e237e40c58e768d9743bc3654907a1de049245cc8e1117123f61a3840491eb3b947578e431b4a05e43ef48f18312061c6f848b991721b2e3658eea91db39ec6ff818d1d59239e72885ab1cdd22064408eba883b10747c446cb8d963b2a472cec11cbe05cc77248e3922a24a4165891091bb3b9c73181731d89232e46e8edc8deb247c092c8cb024a1bd470148c191823baa470ce6b1dd605cc76548df8e2a236c0b98e6291bb39440b98eba91b73e3476e48d7a196468a3d3c59f0caa0d5c3b780b90a8600a427389710f4d234e3b780b90a8600a44be48bf9d82061c74d485182fa37423b2c923123a246c48c8765124d1ace09f8850807b151401e454fa176153a1aac38900520d5435948bd917a05dc45f48d192320f3448b454f8a7e153c1c34265850e09941414807900e0a1a467cb1307a62c72428c29300110c862cf84e7064101f6022885080f301f403c48cd80ee01cc240407980f21202465c1251ce9224644e8891118f3a340c38eb891871ddc1c5451d8a2a147452248c1a09638d40ba8d8c857b058415e4223844640c244cc8991942239c64d8173193d219e4338894917f060c6cd48bd9b4a05f475747a78b3e46b44ca46d98f4e1b6245cc91707a6248245bc1491f4d21f68b485b090db169445b480990da21f23efc5a50fbe20241e7896c916f481c4da48b586820c8a433c19910cd22ae04c80c0914f2e541e78b7484db06dc13681d49143273c16589da8707270c1c18c8c913f) (ReplayFast.packedGroup 6 0x7fc0e1440380f601cc201491b9792115c5df48078f9205c440343c3878627b22cdc59b1d6509260f98248901f203c77741b5836a4ab2007c00f1d9d23e682c85b70b6a49fa007cf2f1baa39b479e86052282003a450c8a1132923d611b82e291cb151481648e39dbe009c7f248738b6a21ca450c8a1058e0b5450848439086377a46ec8dd11ca238a41fcda7107e360a477c70f11f1239646e82d705b229ba471c94f05aa24ea46ecab7135e0b4c5a848bf81ca22fa46dc149027a3a42469c0c704ee2d7a461c49f1ec922fe94e90cb06fd21ce2db88728a3f109c28f48b592f625bc4a489ab12ed22be4b289c1059e24fa33dc67b167d228e77581831ba5227677581811cd5226e4aa8a8905a62c7a42bc85718f9225616c82d115111d564e487111289022633c91af112a29ac1658a80810f02240438754816b031c05a483b829a20ea44cd0ff0bba3df244ac2cf05aa2c5a18cc55701220c621f7c2cf07dd0d364b4834d1389114e2f6913881a7034c615845708a6313243cc40707bd21de0da81fd223521ce07292e090af2d64624482594aa284c502819b14590f9641289c6878727944f0819b13c50f062ca83e50782411a055d1a501564a7404983c2909b0dfc2df434d869a272217fc59505fd20964c8896b0336258227bc0df09ed207e072882490133a6475484fb1d1517a68cc8171020617a23efce711be6062c75543dd99060f74643479f803e0074025804d02d22264457879e878349fc1e043bf809601441df47a78b2a226a3bbc5730b7d1d961b685be8af7164c2bd475ba2ae374a386c5f511dd177e2ef8e528467415411946cb8d963bba37ac0c70cf91b2e736817f1ba9192e11882390aad0c6e300848485230c6c14845df82fe37022e5c6cb1ca105e60bc87148a3f1d6c18986ac85fb147c17e45c7827a06722d0c057091914b608191028a3b31946308a248a2b249c495891525a6244a0b7c09d02dd13c602784f0827704ec42644f582ae2cb2266c5db0bbd08ae316822a88733b64745818b1c1d0ffe03a906c800f001c42b43ef928224c4969892e878f03a420143ab8dae3eb4451439f9526091c573438992b64b4c4b1435983fa09b21aad28d265109b613281ca802f009c053400186aa431c000815b23f2005c7db859f089a233494d848106ae139c1ac826d017208dc484923b09822542136c01706aa167c7db800102b6120427385431f2e17347ba8355002e3edc226826d0002056c2cf8439211a1242136c355002e3edc000815b09020d148638f970b9a167c27385431efe225209cd0791ddd04ae83c8eea802f04ac2d28017117d04ae00b8355218e22d4000815b08a2113494d826d027245e4095935f090e2d844a89175075509b600b88cd0002056c9068139802e00040ad929b06aa431c49b812b11b648ec38a817523f225443b2412b802e00040ad929b09e9042633086630b9a0e7a076c08f103d01f615b82ec802f00041aa90890a8e188c32a81dc800343bc09c80ed000216941aa801702120e141b9826d01c601e412b400186aa431c00b80ed02720df4084838506e609b490e8357116a0e041c4800105ca0b7c74985fd25ea03bc42281f500fa153c777887307de1a7c0958e6c8003005c084928d002e03b409c83850b4a04241aa837304da059c318921d218e0df41ab88b500fa0e041ae80e307120f1c253800105ca0b7c404825703ca21dc471901d077a147428a88dc878f005c0768139070a1694084835506e609b4071870d04ad0ef67788177030238ea09cc01725ba0422076c38906aa03b41e383bd0272005c084838912324a3409243c7827203b400b810907120d542d283c701c60d5448c91770bf904e6076838906aa04e41de801706aa04e41c485a501da0f1e1e3929d09990f1e7cb85d9218e14b417087a68273005c084928d027109b611885a082730e24076835504d904261c480170b4a042409c83ff078e0d5432a89db22ea4a6490e8f97047a17648d1836887ff0d547b243bd877a0f8c22643bd899a113209cc109002e0d5486385a502720ef48d28357078f0df43ef43bd827204241c4801706aa431c2d283ff119a1d9483688de8757171c2e5413982120e2400b8355218e04e44848347077a22d41d583ad0c9602a464c844c877b24241a38355002e04241c48139218e0b8490e83c70b3e0ef21e3c355002e04241c4813920da0d54084838904db431c13643bd878e192c05441678c023dd2084c3551f6e005c31191752112151c1c486550b4a03b41ff83bd011e236c48589db00ae0b7c0b381090026060447143ff86fa0ffa1dec3551f6e005c8ba8389218e22d443a85c7143103b61aa8fb7002e45d41c482df02d62384076438985d21bd43bb815f002e03840d483550b4a3edc1de90890a96130431182e70a7a0e1c863863100020d7445a82e1243a0e223bbd157002d0e2603e8477094e242c3218879135a3d643018389060a079448d40f381e639da004c989001114562e392d501aa032c70343bd868e13148c843898b8e4b5406bc0cb01ae3842004c9f9001104e68c980e50999005e87783bd002e0d5486382e1089a233409c80bf0172167c4ab908c827304e41de8017089a121c25f84c106aa431c2288c99116a227209cc355077a0b8400b844d0712230c86384cd07c622d403e935f0272))))) (q (q (q (ReplayFast.packedGroup 6 0x164c2b983b7219a104a1dbc3b70b2a0ec493f85be8b570ec41fd455190be0cdc99544e7a53a22f2225c13f02923a0217fc6550b2608362b987650aad05e62b792ac812315342a287f90b720d0c99c4009801205e42f2855101220b1496685470a7e4a342de872f0ba2420426d84dd1afe2d5c16b838282f30244004817905fe15b410685d52102112a106c6570e5e0b142a6820d2196235c92793628897455c05692dd26c50bfe24681790012287c27a897484d716fc2b992c482f300249388178836f38c40c58de282f30024946936320d904866578d0902ea3402073c02b0241002600481b701221cac87582e705d209a40e18741139a272c4ec82a11b8205f475f400982f209ac0db80910e5643ac0738157049641f406d8157023e00ac27782dd05ce076c004888505fe084c2d58e270e2a063447642ff89de139a0bcc09105be0bfc13590eb036e02447ea819305d218242b684a1093e084c0bc928720fa202c0af844a8c1302444b28213036e26bc46e857f22c20f240bc44138aae1824455426b84d60b7c048426b836e0244395841301ce055c08f907d04d6168e47282c488271cac17484130b461282209c2e9036e104c50f45a38b2a168a395c1b714d11c8e2ca8557074a16fa2e9c7df0ba637f40c68e788ba706240c38de488271284823848e85ff06dc111409d813a05a20dbc2ff000a0bd42ec85e309b61744048865705be06dc2e984a108261c8c3b982e7149d1c8e04882ff000a0bd42e982df0942219c209c7230e550e2e4d682d713750bfe46f8fd50ba63f24048865705be0b0c2508783091a3e1c182848b0af20d441c582ff0825237e04885d30f06219e16e886714661b62433ca9f05d91e0e395865705be0b0c94184a08e5718ec247464b85ae0b644e545d394d6228a2cdc59b1d910f1e5268a2b1c8d0e1663e8c2712910306060872b017d0c6e3c18b3a85ff0ebc1e3429185ae0b444f841158d3e0452048c09105ca0a42073c0e704950a462e9809102d60ba417f88fd12ea038c05380ad234a09840498381070a0a4432a86731432174446f429182d6128424f829108ea194c7c390810ba20ef4325889b0e6617ec433831b12590bfe04882e905fd237e7ba84748ba702440b585d311be23f6174822291bf02440b58255015a15cc2bd82e912ea09842dc48538e460d443bf83c08ba7024412a824b05ff27e42e9409190a60bfc048816b21d2088a429c2ff02b2439c04885d382d629a22bdc5930b2a128217fc09105fe174c2bd816b05da03a455945d385fe01cc091457b85fe15ec17644e78df6139a2bdc0e90b810bfe17f88df0122122c4b242ff8af60bfc87585d311be02440b5847511363e1c136874102f223f47c790b910a515ee2bd85d391be024417f8fd50fce2cec55485d3080a05ac559c1791135174e04884a108ea127c225c5791eea3e1c2e685d308960ea414093229553128423a8571208e2a96245866285ff237c04882fe91bf092c17645a38ae216ea17fc16b0445024617f816b0122057432a89750ce601d486580ad234617448408474812319541769157249e19cc23a857921021744048415d81c2057217fc4a105fe03848ab90cb08ea15e43298351210217442d1855685ff12840b5847513f225d413082ff11be226a0e0c1ed03812a7e7c986d8889315c499e8f750982112254bcb4b05a62ab2548c0350072396a537d2010db129a6534935d1d6529a60bb81831b41177e534928d0bbd29ae3b989648bbf177c7704a69a09a3b8252ed2890db1293e6bf8cc916ad24b6496909d18f929360c0817b1d65291e94686d8925b24b45278ef08db31b646d581851c8d2916246889c818b239c0628daa946717ec08d4a2b82ee38ea512d1571451287e735817b1d9528765568247160508a62c682289437165430585be83c740bc0f144e79d463c6479d8f2d09ce388250cc0e3143123f647e817b02fa364250cc8d725c127e6091812100e6494a4e8cebd02fa36fa4abcf6b266d11262e685d3089125266308c3891f727cc5a5447592ae27444a44469828a0524720417f9b0205fc70043db866e0f6c47d846888e711d4239807e82ff05fc6ed412f824604848ae812e88d30cdc23448d781c6235a453c8a7173527ce5998b1b03362c3a4ddc2d914d1185e4dd86668be717cc30b49ed92e22fea4bbc97717b927861698aae93b71ce4222495793a2255c59149d185a60b2416b8a8c935f26bc388c71105ae29d24e4d2dd0b8127169009328815716548d28e7d015525c630c897093831884559438d87e215cc1c649bb8c362dfa4d7cb6505a62b024d6cb3105a62a5a4cac2d905ae29b24c8cb7f184a066c6294989a16a2f624becc3325a62de24bdc057186e2a7c6424977a5a62e324b8c60f0c362e0a4b7ca2b180525b65b0822292cb374c4b0c1851cd50e0e1c18c9492af0b241668a7292a317dc2f68bc884bb09744a8495586960e724a8c10f2681253e16b894985a22c6a39fc73f25c9109697d828f084925166328c61185925062f68b8b10811ace0ad92f283f707ec767439b80860e6a273c0c90d650efe2ca83bf0a96139c2e1454b8a86152c2dc466d802619b22edc5d30bb6190a0bcc90b02f224da227c44f26b524fe01a90df0c09031647380c51c0d20be00282f5105d24ee49d845b187d24ee9838c4a9263) (q (ReplayFast.packedGroup 6 0xd3c0bf8b6703c22e3a1a7c34f147d05fe00284990caa049c168854117be2ecc2c98fd909ae104c22a85390f0602c40bf456393222f3a2a0c5f705a22f7c5ee91450aba42ba29cc2d115b1142e884894e885f133c5118bc102ca12646088497184a2f0451182e115e62de40c8c0b1040e06421eec2df032905fe6f58b6102fd06560ca8a410a7206541ee85f9092206542a085392056307c2678c830c1e4cdc3cb87450da62e442178fd90bc62c142c8856318f110be30b8c831722174463c850b085d178e7ec8b0509ae4d4c5574563a2be2aba29cc541032a447c217c9e116990a660e9842f053106560ca86448a6f28fc1a78a228a3328fc4208a3c8947179463e41958f5217e42a08491032a133a229c1e30f023dac39887ad1719078e8da910c832b128c7ec82e31fb2125410c84a70f1a06540f18b410a6e114c3cb85630da6146495d90f68a3330649578c1683c72bfc95784530ac62bf20cac5730b4a19a43cb87930e8a19e459e82d90cb61fcc29a92b503c6297c53d853903a6145c28c90531db2065478a44a384321ed444a84a305a21e049968bde8b7f16fc2f285e28f6b084c86991b50f023dac3d6c841171d1ea62a0911f132918660e984388a170014316865700260b7413192b505f23e4428545418922150430c479f843227b23c5d11d18e51866267904f0bf21e2c61a8c551482320c20384550c3231fc7ec8b050b1a01545c8461988aa18642038841054a1e546b58c710e2e09cc2bb8c6900262d323c5c4a5043227b43cf878b0c891e7e16c8aa08f174d2c3c5478d85b22ab23c5cc7d042630c40b58bdd03c311540f045f9990e0b64558459d8bda17dc6264541800a124426784a50b3a15cc2a090470b2a473c46b88528b3b17e42ce8be1059a2aba2cec4cf209e444c30b8c87186a31545a68b910afe101c30c85ff04b619bc88a879518f21c744e0859d18e1185e1098a508bf3185c88985f91135185e267882b222617e6388857f0bf21e047b593450c2d17e68da85f90bee2cca3bec60f0c3625723bbca2f13fe28ec51e8425147d065e96e88fc832b065c0ca470da5d22f82116c25f045918be16c862e8cbb081c10189ce8c8b0b644ea462f85a2273a0d7c0050f8a098c134862f058a4abc0d7460985b20b4454241af835e01d447245f585b227722f2c9771901178e16c82d115151766869895a884b17b48da87870e7219342be8513084a1f922e8c513207a22ca2dfc2d121a62d9a18ad1f9062916ee60383cd184103065b080c110e9151e4a682cb12c5150e4218e448467001406e82328947128c8da453f9232216226ec9fb05ae295a26dc91910e9128e168895088d329441688a0c885727ec52a82a11409102e8da85f70bda26321aac60f13310d1e4ef89e7181e279218ac22306d221d409a9203026d078e3ac81e281a7129c069417382e62d7a17ad3510f5102f609f80bc855b053423442178296236a021c0431059071e2a1840a8167031c05941af8cba07220b3c35512e904860c08828817b07ac1564005800a35d2053c3e909490016002806300ca029c18a81c6814f0014031801d00d2059c05e81212156029c3cf4121800a018c00e80a7024206ba0e3c00515de0144027804d09ba35b467585f5106a355a090c005209204820d7caef02ce014402684db09ba1eb43e087b50f7214445ad40bd800a0144027804d0bb2178c26e80bd085606bc25f88f7173106be00280bd0bc61764215806500d2059c24084ce817b12d400284b316da02f43c68051009e1e2c2dd40bd95de059c028804d09b6137446288f311fe2c2c5ad40058eee0014246408f8762128a002c005096a35ea002c7df0eee2f54002834680eb0b941424005800a22b40b385470a7e16e44df8d0902ee3402002c5d1035e03bc946800505ea151c29f85bf042e1e3403a81c704de023c458816709b61374551408f9ad234146af80bd19a901d604781670bca0a2c03a80a68ba319140b385470a7e2f0a1a3c82f0921085e0b385470a7e16fc5bb4167a0ae085c0b384c5068e019403181a8868f059c10b8b55112e085c0b380e920ae0d1c2d941679016085c1758166842f17642e882170c8516ee00282f509b613744de870c842f0b9410b44e1868e12fc8ca421785da0adc27081c7042d138617685bb09c20df430444e19016059e464878d09c2059c00282f509b626f44d94217800a0bd426d8d311ae2345c3be82168b7735d482b85d90ba2190c43383470a7e151c2dd84bf10721826270860890cf1e342a3853f0b7e059c00284db131626cc17d8978901717642e886428c13001417a84db0c111f7e2598d7a89c3001417a853f09c207fc88d472b842624920b3c1670bb21744483416782ce17642e88643056e1f7a0b3c72b0a7e059c52247dfa2ba415a3bbc53f0ba23dd2395cd7b0bb217446ba84b30c81191690b8cef02f6331a1b9d2e70c8909ae39583730b26195413580e3015a15cc96b426b84d60dcc2c9877704d62724395426b86e61cac135826112e909ae2c9928d259a09aa3e1c01f00ca04723c1c0e311ae02b21b9c0090026197c24689750e5605ac1d08657234a00241318013113a4a2424f84a109163e441b993768e571cac5344765839e246a3a0c1770306367a395c8a30f0605aa304c9bd0f862a9a144cb61051116f68fc82228827) (ReplayFast.packedGroup 6 0x11dc18a824d05c50dd632c88ae862b01f412ec65908ea151a0f0c03b08f211dc25f85c2832b103c19f927920ca10320a3c6150535048e4be8bc0807706540918963130e0dd402b803a824700ec0918195028e288c1a786010c4619020a3c03b024606540a381e1062a051c9bd816b00ae26440b2865123d60ef422a89f319f209721dec2c916950c5601d8195062a051a0f0cbc123d607820a3c147076f258c4c3805706eb27d44d24147890e051c5d18bf900ae25ba10cca2300ae0d3a0a3c487028e0c1c10c819b04e10c1e1668a98828f05ac183805717be2f749c18a8517b2027c28d83bd028e1d046d44205939e274c4e6819b00ae27620cac2df024700ec091819506ea258c8f5820486fb27541668a0886eb47ac1a3831486cf0b3454943478592205218ad1eb060f2a141698b1a83c30b2459941958076048c2438585032a25cc4c3893900ae269430791eb129a3e1c4cf84af0e01065601d8123090e47ac32f85d50e5e29bc53441238076121c0ca8123060e05ac0f041b183622f7a0f0c26114d1048e0ca83c900ae121c3f785851f0e048c0f08315116a25e218ac58500ae26944d18987133e15fc17d8bbc83c329741e341239aa6048c16e8982832b121c267819503c20c1e4d4897300ae26944d18963130e410c4cf9383040b2534163893883c3015c3f785851f0e1cac4d28987129a26ac4cf4195899e015c243819502d607841028c03060e2e8a102c1e1099e015c251820504320c1e9698271859a29ea10cc0570361081602b8bdf178221043cb87950e761c0c38b92f717b215d43038c69150a2f3c7df84951765078602b89b700ae215c26782190abe30dc5f186511486078424a8ab10b7630841028cf506ce16041a587048433015c64241e18ca2315c59784550e7a33e4639825d16c506c61668aac832b0b747c38487032a12542c287ef00ae08640f081b104e2084c50b427197fe2dac3d08b2683631614415858d10821e5c39d87090e9e06c497b8c1714720f340588954836330440d88c2e83c3078442087970e9e09c45728ac513562ba2138caed03622bf210ccc7d180630f42bf866718de1e5c3818c1d060e30ca0cacf87090e16143f7805712e2065410c83470b1a199c3ca8717062a2cdc6128271189d0d1e0ca82190b1a25c41ba86670f2a1b7c38e8b6b068e28521bac97106ea2e345bc904317110dd62c686670f2a1c5c36f871d062a0d1c511904314710d1e093914505362cca18ac213076d08662c689710cce1e545c78c530c9e31bc5a58c33080e27020cac971160607840ca8af683c3084c4f541958dae1e5438b86df068e2b34893812705362b1a01dc03d043207841ba80ad007600f425a83e3032a12d417090c7134a0df44a34195896a431c8e3831509220fcc1f685b3032a10ca1f1c2e1218e0f8c22990830bfa24a44918913124a249c38c890e88a7431c24d81391252248c4898925123a109449343e3a38e4424841883286fb26844d1895b0e32269a0cac31f032a00b4851437583c205aa1adcfc906b5078616f803a815b02b40f0803d007612d4170908305be05ac52085fd16c212441be8222862b477c32440ad83c200f425a803b05c2420c1ba831507f24dec16f83f1015a18bc0b585bd0bf90c5625a82e1210612441f6837d218e0b7c0b583150c5625b42064315a18e16f42fe877683c300f425a803b238e0fa486382e105be078463c8c7f19062e445f08a41160a4ba434741e1807600f425a82df02d6126c8e383e307d2431c18a8776807700ec4d3803b007a124425a83e307e60df45208eef1baa05d40f04375807a1aac2484241a15a18da01dc03d007608661f8849083c7420c12085d0807700f424883e30d5600ec4d189a912fe2694205860f12ae1e0201dc03d096a1244355837500761c4410c845280770fb41f983e304320f242d681e30f023dac10c85bf00760b7428c90830c6d16b66408c21190a15742c091b50f121d3c2d6851b0f151aae1f983ed10050ede5138a3118fa303c4fb4315862a04e2002c005076d19be0028782841b001410642ff800a0bfa135c00504d519a600287228cb7001447c4617800a21ca308c005117d0c6600283188bf3001499f45e9800a17a22f2c005103d178e002884c8bb3001451045d1800a1aaa2c5c0050f3915a600292e086e300141b844f7800a13da266c0050999158e002861083bb00140ee4557800a4b5a1d1c00507451506002881a8137001404d4539800a49f2285c005250510be00287c4874f00141d34413800a47ba1eec005234d0f0600291aa86ff00141bf4351800a1dba07fc00501fd0a6600287b0850300142ab41e19d9e3bbc365909116c2254a01dcb610f920acc01d4195a12a41ca0bfc2b3056a204a01ec49102fe269c4c3803d134e0b7c4b1895b033626941659109129900f601e8191a6ae258a01ec4cf1352261c2fb803d12fe12942c58191134a15a43c98679223224e20c8d10f129a256c4c385f721a619bc12d872b0f2a15cc7ec91cf0dbe251c14c89a0807b133c32b89a9130e17dc01e85d9134500f624a80050ae612940c883512506165482383c1255e235c140803c832300142b984a510a6165446b904682ff0f740ca8491099e05fc520870d092e315424c8c1f17c229041708b0503222e420bfc4cf085e142c0b584970ac6))) (q (ReplayFast.packedGroup 6 0x9144f1855d00d62f6c3148599218e0a5c2c187d30fa216bc2d885270a4a42e497681f926b60174275802b13e220dc1508e951dc2487c09e82911fbd01ae39f9346807f0b8416f8245007e17343148bdb00d628444f18f870cbe282c506865d0f5501ae16f803f0c522f6c31586710c1a173417282e105d201ac12a865f151a2fd45718bd30406074c2c48127076e1b4436f829b16460bd40f0406b85be00fc3148bdb0dfa19c417282e105d201ac0ca8f8702462c2c1da8be8824722440918844832b09145fa8ae317e2186428980af0ecd01ae01f862b05c217ec09a403f853a0b8416f82e9048a01ac0dc803f1f2e431c5ed81951f0e2fd45718a1117e22eec0588c96832b0b7c01f90c717b63e5c17482e1053a01ac0dc8b61048a0e0c08483bd20b604d40ca8451032e0c7450783c3141a281c858851c863b0ea418e8944832f3f040cb82aa87532b845f58c7d177202c461d431d8c3e0ea418e8ad321622eda18ec31d17b90ea65e28bc70e162ec20cac03b032a0ea21dec1550076100c1d4c80f12890e0e5ed8ae314222eec1c19116807f01ac1d4803e876b144c2878bea875319cc5b082df0caa0aac0b582e912ea19bc47e403f80d60ba416f82e1053a06e45b083a912d200fc47e43a98bf6416a01fc0e317e22b8c5fa87330bf62a34443876d007d06e67eb85c903720ea49bd803b1fa625d44b443a984d625a20dccfd70b264cf41a7808f84d60aaa035c29d05c20b7c174808f17b6431c2cc806b17ea06e499e834f04d6259a0dcca0f218e166414b8c7d077a126c24b83a9177231941da9199079e06e429f43bd98fa431c1e68c65076a2eac1e9854f0373465419f90b880d70ba416f82e105ca023c5ed829d077a2f8450490c70372126c24b83a923320ed403583fb0a7d0ed68e2800912c50ea622792ec83730f348638599052e1ccc863849d0caa42e497683b5075207e49ad805d037246642758f9b0ba621642bc82a1119e2c7a1e6c59923920d3c7e087330bf612045d684d0877b0ba416f82e1011e2f6c8638599052e0a741de8a11079305ac43a43bd8b32431c99e834f056309ac4b142979f160ee4283408f853a0b8416f82e90c3e023c57189e315c23e1c56e8511052e2b7c423808d1f16126c83d8ad700022b6c22b932a852f3e1c56e859323d64cf41a78a5b1586159c56a81bd0542073c14b408f89f21bf416f82e9048a074c1de8bf5141e3e1c5f5808f056247ac1e48a8b20ee2c840de8ed285632c2c15843c997d647ac5459077164206f4741818b1c11023e1708245015e3e2c06e8767093641ec7cb8b0b011e14021dec58903a60b9416f82e9077a28447c38a0b25661d1c33f865d076d0ef60e984f90dfa0b841748619011a3e2c7cb83b91db22024160c1871d6d0ac60e982b0853b0b8416f82e9009a012c0278523053a2f6c40687d50c322122158c7671dae062c744429d85ca0b84174829d0582015c15888688583148c14e885d0f9e012c0268863056221a47c3885b0a22211a158c2cf0fd90a76291824505620a7416782d1128e013c025804d0ff618643e3429d85820a7440b819b10210b06480819b11510a76103825f0c3e074c2c483b70da21b3c36f87431eee0a7480482c10fc61f847c392b30fb90b06027804b05810ac612f8523009e012c02b82b112061f8c40c861f03a6162410383b70da21b3c36f8f77053a4024160c2c1031a37ea158c2d1128e0b4416586230c62097c0258207077a187c55c81d30b120edc36886cf0dbe1d0c7bb829d09fe402409f81f50562190c37280130d3e1f2c9a692ff030e21ea1dec5230f71097612e8be1155e0b1c5a640ad896e12cc05643b7a0660bb21bbc3dd026d0dd685a87b70d310dae7c38aa686ab4a9c8854353807613221a7c9e900750c4e1db87ef130e256c02b89a500ae0aac1898993129a16147c38fc104b625cc22a84070c9e0f7c4cf42ab85be0eda085c13f02160aaa190c05d09d50c5622889a3054a267a189c3551336184c4e342bd9c8a377c0c48e36849b0ddc1b582808483032c1cb8312845f11b423887f8835f05ac767807994862f8a02ac4b30075001e02a803b000e01e425982df0cb2124418a81af0f3e28f20d7c659145a320451a892b14aa16748da86c909ba1e1c28d80130e2e292c2bb8c68824702341764079800e00ec259805521de05ac03c8139069e048a03cc65904822094208800108d1001e01d8055045e01e425984bf0c9a196424883150b824ad40d7915d057a3f947778d791e1239b479e8f590c96035400341af919a0b7c25f81af247641b43e48161049906be0d782e5099a1f2218ac8cd05ba0c52126c4bf25620e448f2424182d643bc09c422f80aa00ec25f82410cb20934412822f09210936259824d119a0c5687781e0813302fc05c802901320c82126c2e106a5090633282e30cb23f6424841e1848204e202ac03b08de43bc0f0824d08f211dc259805500020c542fa892a862b0c5438889a8862b195c03e858b21b607f48bc85590bf9015601d846f03c2114418a8c13184a0154511431596f217dc8da87811ed60c5202ac57f21a6171402a41e183c200ec12682df08de2e3416e8c81186231442288407160228f42c68054845b2f746288c1b18ea08b45804315a68a2dfa126c1e1007611bc1268001112a0dd2126c03b08f2) (q (ReplayFast.packedGroup 6 0x45f201ec5651ccd00a62b985950aae411a011c04d10e9006e01e84d08033006c1fb935907e2152c00c838d00ca019c034890480374d641f8854b00320e34268847908ee006c033890480374d641f8801909a211dc2a5838d0ae60e1c07187fd03fa13cc182802920e1006600d83f10031006e1f885730b724d6423c84770b86094c00d802300421f0c4828391060a010433681c2803711dc23c93590ae616e4100863f120a0e442e182b700460084498926280334d6400c927b00790066175908e8003000400c82df00360814044c2cd0555006e000801900362902038ce0f052637c200dc2d1059e2432000c2df05ca000402b81e704b9000600d8001011e18ac14e82df05d2195424b821702d607740cb400185c2006c24d807100020064122825f160a307c10390f701321b3a00dc0710032000412f82e10112167c00d8b0518aa320c9b480a90c424ba47d886ef0dbe44940848c79061647240e88c668213097c8789125039a31e4314850c8153000400d80710032097c38d80999eee4ba4804401b85d20b8414e80890036023e16f801902d60aac57d816500d70024767401b89323f0400d91c9042e042446684e100d5022604490ef05be0ba40b584da81130a7416f82e9011e127401d84d102d602247e084e70555022616f816b05d20b840388001003209149748099160a097c10380892011026617a84da811f0ba416f82e1011e0b847c582e90c6e3f4c14e821705be1422047cf8b0caa129c24e816b0bfa04dc09a90ef0056009403d880f1eca22942c981c7041e104a044c6f10dde1b4c36f90f7182a308c5988127028d01c69b88018807f0f7480340018002136400c400180020a74174803f00362e42035c09906ad006e2c9801a807f0ba4000803f00d62e42000c001007f015c5c84001971a006414e82e105d2000401f8b911f0e3f043288acd171e2e245b58b7916e2081c269855b267500fe24d8499007d00065c38b8d00320b84174824500e214d429785330ab6000424d808915a2280c5ba88a7016243dc36a839c81133e1c5c44001971a0ba4170801900e2156c00080891f0e023c5cb8b73159e28045c08f8b016219da044cb8d05d20b8400c80710ac229f2038cb8d048a01c40448b91011f126c0008f87172e28045c084571dd206641554089971a02247c38b73159e28042c780b1079e21f2044cb8d15a2280c5ba88a7040e160c87b86ed0b6101c65c78b8d159a146c12285830b5e1d843ae87390d9a27fc122816d040e43dc5bf849b16e1006616f801916cd01ae32f85cd011e3f5a01fc001042d006e32f933d0b9a0d3a00cc2e505c20b7c00d8057003200fc054806b0c9201c40b8406b8e6601ac7c588a502e202244e78a5b150e49bc53f408982e2157445082d516fa022456186cf227505c654482d5163d01ae24d806b17b902a600d805705ed01c6237800080d70004324403f80360b940f340198036188c14e82e504aa094c01f8071003100fe3fe864880330a7400d881d20ee0b7c17482e105ca00645ed86fd04a60954324805708e643bc450803f15862c7458c8a67162e074c2c4820308f614c41db403f807e0b545718bed17a6074c0de81271d0500fe12d861f09aa296c5468a831502449432684070ed21b7200cc623254a094c12a859300ae4b6414b886f0c9220049ad842108e643bc0ad8027003202a48cc84890446049448a401b853a0b8416f82e9007e01ac00d8bdb032a05c20dccb6110e9065686382b10c52164c863829705360f220b8c2df00362f6c01f865905ca0b84450812325d9006e0358593007e193432c82e505c20b7c1748655048a13e437e801b141e278c3e887d30cba273c0e98589076e15ac76c8f110da24cc4450862f02920a8c3a1834900264acc81e8a0b0a2e15bc9338fdf0a720c64473401b80d6095401f829d05c20b7c174819526f6006c56b812702e20784877821682e30b8416f8ad709f20a74174849905362b4c26d831102e20c9474c401b832a13e437e806b0b260a7417082df0caa074c78d84991f16006c5ef4195807e0b7c0ca8a8b05b2259a0cac19509f21bf417282e105be0ba456c81d30b123b6478882a10372080c1db86d10e8640f43198f1721de10e4745808d058106e65418a67024e0bd4745419580d6164c14e82e105be0ba432a849b239a3e2c1358bdf128e006e27c86fd05ca0ba40e98f1120c6383c21c82a101622d842f48b150ade006a035c03f05c20b7c12281950dfa2f6c03581b8842f00ec26541b99e36074c5708adf0bda144c2be8fbc80d70b7c0ca8bdb0dfa0ba417082e5007e01ac39985fb0372126c7c582170b92110482d831c842f136c423845f087205c427d8293063e3a620dcc2df007e0ba417082e5053a01ac0ca86fd0e6606e42fd8bdb026a120c4d88217045a0a44046921d247a0ee42ac8a6910be4cac2a8838f11160794254887120150a461908bda845b3e2c19041b997b6125c24c829b1f160c8c148822d000206e218ec31d0f1d0c8621c81d315c22b7c2128ad6863b418c29084fb03a63cd43198ae08537125c0038fd312ea258a148cbdb15c21b045dc81d3016238320dcc45f108e18cc3c7419585d20b7c17082e5007e01ac86385990c520a5c85c92ed26b600ac41b919910e901ae5078a0d0bda157403590d10ebd048e0fc832080d7) (ReplayFast.packedGroup 6 0x1c9c499413b889e43ea06fc12d1f0e1614238846d08de12fc4d2807f0629023e06f886d011d04b60948a49130d04a623789a481bf25e44dc83091366144449e40558a9a151406f8350803b007402a4127803a085a034c01d00d1045600e8352815b00740564113803a05fa085c01d045d001e00e80068077007401d4091803a0242084c01d08e5041e00e85e8820b00741fb4099803a1fc200ac01d002901fe00e85c280cb00744094063803a1ffa026c01d0ff9012e00e87f8806300740184023803a01fa010cea11d0212a474f401f8942111a00ec7db20920194031801d0352008a00ec099004212dc00f801d009601340b486fa8043007400f8169004103ee25d84c11ec9035e2c9828081a3100433340bd8d4e1b1c8c6812c81533cdc1cb8f348043012c02680211d4e06347674099a092008e0258022811f183c8ec8840810f29941678b1080ab12dc02a4005800a21d203bc0db049501a632985710a81019e2fe8b61057900fe01f843b21dd014613188d0809f2d840988267050d008634d80211c2a013c7038d8503060b94006821b0f45013e01082e71c29008601087c31bc601346f88051009e01c409d813f1c1e07ac35740218042019c137806904de01da028c065003e0144137850300a209bc010806704f201a60e18e0a80a301346f880511c3638942138e1f0846013c707806500d2021c04786e9017a18c424184b31c41023e0288e1b1c3a0cac027804d00e21e6c6f88e25084e387c70781eb027e054c0eb86891c0e12ec42a83d107b20f5442788610f4e212a043c04d1be2014470d8e25084e387c211806500d212e423e407780ca007c2824049866e0534345404399ca1654660402da34a29a2006c02d1dba0124747800d008601dc44282e71e423cbc06d80451a723f541258b3b234a02647288f2b1b76034413b803510763cc203bcf2f1e5a01dc0168edd009200340b5848d09160b7c02b9081093e0c6c34a40779e5a00b476e80491d1e003492d882721d6474c2118435087e10f41738f2b010e3c840ed81411ca23c3c0f4827705261abc09d4043801a00b476e808f1ca213d46dd8043049605f49458eba808700340168edd011e394427a8dbb0496036c708808301523cac0ab907d1e520cdc01980491d1e050449089170086035c13f807681af00b476e800d02ae43ac11d408f805a3b7400680a91e560124747808f1b76061449080d704ee0b9c79040d7821a24445ce889908ae249a047c035005a3b7400690eb01523cac0248e8f008a03840ae91a51e4209dc07d82931e1e005c0ed8f310c920b74170883b0a2a035c0bd808e81f709dc078812902161aa40e78114815300b476e800d1a72057c0d48fd501c236ec2b18e51030a00b476e80491d1e057c0068fd5090a06a40708dbb01b6384483e8f2901523c8448b827708d620843498f0f09e22492054c02d05ce3b72052c647205100b6052802d123d029605281831b75029605281771d7502961d081811ca1028e09e916c81330ec427b4049801a012479480e90fcd01269398ebb16c239440a88193001a1d2c79081450c0a1a74358813122aa00ac2118f2f088210dc7938f2b00920cb487581a91faa030c06d8099127e0c5c92a81e881330e4c3a88f2f24da1104255400d9e5a04140068e8f009a1144051803a801b3cb40068f29096a3cba006c0a5001a026479687c30075029607d8f2c801b026476e80d51e5a04f401684a71a6e34cc72880f1015236ec2e5819f245a1ad435b86bb0d2e1a9c2eb869f0df21c3c66f90290222101c310825b0ed217fc34686bf0ebe1c4c0838e11009600ec228841906620d84449924b014a1af41f0800d0ac20bf497c4107a4ca1f5c922808306be0d8c3c880a081533cb405481059e5603ee2598f2e8153394404c8edd01aa00b47968451066e469401d8e1100a23c9c3a8851e814712dc79740999e5e12dc79640878bb21dca016c193005a22044418087234a1c7c2e540879e5a064c0168883020e00b474781931102220c797871f1ca2041408492951e5203ec04a80a9008a026469b8d331e621704089900b0d0e1a2434886a3022209bc13d8ef903fe021c8cc81c2810f09bc10983d30b4e16a43b880a3010e0b543cb81cb181a3e1c16f8c86822707c40f68ef9107a3c3a082c02d0326220c08481051e42064c0168881110604247478f2f252a3ca407d80950152012c022809909523cac91d8e51100e11ac351917f0d123be48fb81e8821300cc083d1a51b7504160168e8f1e5e064c4418881012a02a404c8f21252a3ca407d804510463be4805883d03d103ee19b832b06623cac7938f25077210d42a4402d9e5e00b40c990a305d902ee43f845b116d01de79081f51e6100b60848f2b0132064c016802501de03ec08188cb1d76062470880a900ee0eec1d883b91e523c9c25480490176477c09a8e511e5634e403d8073017208fc11e81e9227a1e9420a40bb9e560cdc1c980fb1ca203bc0168d390846110c24a811307ba318420a8c6507b6180c5f9407782063aec0c48e11032603ec4658e51020e04140778025005a0424795804d1a7202ec03b807301be3ca42548337026a108c22181131e5a105401d830503aa2512084c5c91e5d02a606180d501760ec47944099827a050c7478b611ca1023e7948ebb25123cb2020c5690ade)))) (q (q (ReplayFast.packedGroup 6 0x1a632a80d68097025c034825305d2059c0ad804b01320d142a5810b03a64b72085c09705d201a40b3923b1179025e0348253009a0ba404b826b09a216dc1f8929d0b6a01940ba810b023205ba0bac2e902cd05be45e87f50531042e174804d012e09ac03484d107e24a7490088bc812f3d94034c09700d20ba402682070d95025e174804d040e4a340fd8069812e042c174915d007628dc0268207101e0ba4026820700d209846ea8ecf02ea3bba085d1eb012e1234174803b0216001c52040698fea025c174923b007628dc91d80fd05d20134103880f0b6e16d401d81db082605bc1b692b506b601a424741db8586076a04bc2e9009a081c1288255012e2d840f04097812e083e1748a46812f0ba40268207012e17f45b082e9078d025e107825104aa02e47c58027004a025c034848c841f0ba4026820704a2095401d810b041e084c2fe921d01721acc111421384aa2d84965925311f9083e174803b009a081c946923b0d95081e00e826a82df203c0b78412840b43d416d41f18f9207b613b894c83d312ec7b2410585720aec03281048033015c00c849083cf00ec268410f868a32c40878dd2832b01fc265419386ba06540c9936703ce271445e41e7a58a25d20cac1e703d2027c76580c1032907a677593670ee625840f3c35d0eb63baa05fc0bf0b2a0d420e4c07d009b0004026410981e21a02026c10904aa094c172804d0b41071e0e381c880b712d402d41dd935e1d520bfc17f115d076e3fa85f883af007424641d5803a123a02ac55300a9028e0c380a281a312fc068407180e23852084c25504a60b94026810911850136026864882130b9412a8253021219220e9c573070d021e0e98659010e0b541658a7683a729f45b482c71621074633d8c0c8397280c4fe82cf1399021e0438b0c839325644af82cf125d071e0e382d108c5071e53b82d916d106f63f48ece835310747cc4197869a0fbc49a417f82fe0b441668abe82ff2a2416c8bf081b7469476580db117905ee1d985d100aa0e9a06dca2901b64ccc012919e81b7036c1738a2913a22d840bd824b035205fc0de84950772065a0dec0db145205fc5b0817b05ce274412584c7075a111c0cbc197084e05fc32488510c66314a0ddd36f17b906a606d81570496131425d81a916c205ec17483bf1212270c5c641a981b6055c125823f22a602e40138025023e0be42ee826320f60b8a0cbc17d1b8d06569b28a8482ff05f46e6417b82fa3652074c0e91faa0ff20b6c01d02bf287c0a8d27112c9051e1958240828b04bc24680130c020022087c1570982043a09dc12f00264802097d14f0919043e08781dc82230d0425d84350c390396133828480870acc4cb828480830de41a180e500860104672410f88fa189c242405b8cb616ac91e83b106f608ca005c04503de09e4312811100b61a8c0058b9281bf36646c2818b1b550346261803a80374574621801a8183037c3f780c100ae2a5c4d240c18b0a03047c3857f0b4a0b740a3884102a228e45c48afd0f2e091c101876d06aa449c369822718d6305c27e8c4e8183015c0878fc1128a0344087835d0b0a015c0608c7d025e0e4c16e80df08b617c430788d911aa2c042c6813b0ccd04be51e819901be4dac60d40c19f82015c32f91eb0b9a002416e934b025e00240af814518864804060412f825e057e736817b030206147678eef24e23752068c0df0b0a015c087835d1f82137c4d1865f05ba251c2c685eb1f0e47ac327894d134a267c3d987af0c1e3de422d84d30cce03443ca80d50e7209cc36d82a70b9e161c222840703ea0ce44d0899304563f7a087c15f02fe065400e810f00fe00ec26189a3034a197c22485d505d2416c2d1410f82fe065400e87ef02da3e1c95a81c902be065c32f85d50e5e037c16e865f0baa3e1c0dd92bf0b9a0bc40d4810f05a62a9c72b8ddf05f610c20ddc571204906a602b8b4b14da1b2c39384c105d61e120cbc19708362d220cbca9b05a62cd20cac7ef267a15b490092c512ca268a0bfd2b509160dd402b863b134600247b2415f82be4cf48f5865f0c7605b400e85d506261cbc0b8ce6d030a37520afc05702be122c1c2846682bf015c7c387ef02e215140dd92b503921614189815f0ada4b144b2415f98fa183c327801d02be09646288c6d180204a422a887882bf151416e872f058a1b2c0b191f10326130c174860b02bd05c67c392b50fde07245528f750cc6007418985d50e5e05b436582e90e4e2aaa0b6d15d188600ea0afc727152a275c0c78a6082bb0b7450e4147828e16120a8c057155a2a9c555814790821e5c39d91b7054a051c0e780de828f3f0409492f7073d051622682f31ec104ee7bc879513b60342096c12d1501041608285c109a20954129804c825b29e49698a9c8253261c06f83071781037e4c380df0fde30d416c8a9881bf2ccc1698a9880ff04b403f808f85be26a203fc07f097e12e47b2407f811e11c4236807e811f11bc04781290c1e261c2f8812d0cae11444d180df0c7218d414f8513134218b40ee87c9129a17cc4ad40df934e268c3ba86790815023e096898708da11bc22885851f821fbc7c385ef01be4cf409d808f134904ee06f812d0fde3e1c33192b503921614237877d05ba251c48f853d0cc217347e0856d258a058c89a8507086a04ec0c982e9031e) (q (ReplayFast.packedGroup 6 0x9341d141db83b6381a014c3e900520da450d420b91ca16441064209a34a088c0dec71f234a06f20f2c10b03ca05aa103c025017108061b88ede83ff3b84774883b1de1044e1668112833f065c4b1414b8296067c47786ba8337066c4a241fb80f2287a0f4c55504850296052891e83cb0b0c28541e38f92253206ac0d5033a1adc2eb8083016a07761e5926483b7387c2548e1c83af07ac3cc41d582f64b4c043408b811602ca0e9d35702b106460c8815880eb07ac03a41cf802600fa0e4d2cd2651046e002811a82a3054403641a78392069c3ab418d9d9e3a9c0c68e248397086c042824883930f140f48b3a80c32894470405f80be09dc352846100c1015e02b842c838f015c4c7419780ae065a0e2c057038d021e02b80868377015c0e541b580ae0d32056c057015906be02b825c834b015c0ee41a180ae0e2a0cdc057127505fe02b817e8333015c0eb419380ae07520bdc057073105d602b8aca82df015c501416580ae294a0b0c05718cd056602b89a6828f015c4a1414380ae26120a0c05717c104f602b8ad08277015c5cf412f80ae31fa092c05714e5046602b8a628227015c557410f80ae2f2a085c057091d03fe6d38d97030e3672067c0cf201d0386173864881b7036c092401b80ae02b400d806d24e24aac4b240a580ae1914520406d913a0e84451401b80ae030405280ad01b638847518153021601b43ec801a80db015c21180c1015a02947518ecb01f2036c71084a71dd6031c66f813d0341006e76580f91aee108c25384bd097603847ab8f5f01960cdc03681410e421ab484c814703ca3d4421f801b265e069419e401b80ae006c8cf801301fd042e02b80ad1301030602b80a5015a029e06d86fa814b015c0568b61143d01d6022813f10c9015e02b807481373eac114406b82f6078a032c3af0135015e0328f8700d6015c052806b01822f645428fc102522e8c82182d317ba47ac58d40a59f8204a41a391eb059a2a9c54990431555027e9399187024d02761318288812f0cdc94b409183fa0dbc0298617082616dc1bc887681130044341407d8286029203cc48d00eb01ac060807900ca015c39481990252073c03a84ac80f3030410c407580ae01943968f6b18b501ae032805701820e2202bc0891352022403a806b00fa015c4a2801d032501ae2c2809123d6015c253816b011201e4035409181220224558409180fa064c0448585013e02441e9807902d63b141308da081233204044c2ab0b0a02241388b668113022403e819306ba1614032848b025200740cd90c705c22b6439b8bda8113161404482ab06d64e0c1668bd881130194044812903360aac1648b0e811316147c38bd880fb16140488097011202740538b67014e01f4243898880fb029c15580570012431c1708bdb16362b6403282a104b63fa403e851317b9029e03280a7033604a2053c2ab00ae2e24303909302d6029c035409d85562e8c0448f8705922ca2044d383238a0dac0448ba6812f161402b89b7012e161402b83e5238a4e1204bc0910b0a2fbc5d7860721264e0c2c2896b02d6284c03c806500ae2f9c00481991d620c6c5e681cf1d8d02462c2809117c62e8c0328057238a0aac7e08009218e42145ed40918b0a015c4bd82ab0122025c04e848702d6029c765409d855647140328057001205ac04e851b1da2029e0b28536813b431c5c681bb033631042888ecc812f0d9c1554091855601f6025877a80eb16140d740658182019402b8bde80cb019402b8aac80cb015c16689a480b33bf478286331e15001600a80050b810156716818b1bb9010e26683728073203c01c400580b247ac00a865700962d84021815b03ce267448f8065101e124c09d84db0ae60012021c2e500b2098c142801300aa010a032c63d1339016613182e5050d015604881b4807318dc51b401f83063bba00ac015003e0b7c009812f1185005600f82df007200541318113024e1f2417481a50d8a010e8bc82c48073029c24f401f85be007c1fc83eb07ea47ac250847e803f098c01c82c5003e0acc0218041a5561f2200fc04104c600e4162905b002a0194011833f07ce007a01cc04104c6004c10586c5007202440e28074808301041048055002a0b0c15a87c9029e055c17680971369010613182c50cae0ad43e4815705da104c15a87c90232027200ac26300823df41318041050e058414581ff002901060ad8041002a098c82e8042808341740e440398402107a016c02d10e900de01c8041006a00dc0198d93152223a4672890a808300e401a80370066364c5488cd90082170201cc033006a00dc6c98a9125ba0e0473540378216016401c8037002604bc4ce82e9114500de4188037006600e46d8810b00b241dc3fb82d51f0e23aa01cc07d0216016401b8039021e3bfc96e83811e0d043e00980e3251a09f486592dd058a420499a410b806e0564085810f04fe45e475a899d02ee13d476a410f82163e4c27782e7146e469443a410b806600dc6d8827f1aa50166019803900b237141768157021e41f4085405980b201f651b91a509ea13bc1d0887480b3251403e803300723714176810f02de443c88888bb23f21dfc02c416f806600e46e2810f09ca319203ec4f500f9059e5b088e08217192427285c1126e31f206bc90b030a24da04cc15b00960ba448f91790371) (ReplayFast.packedGroup 6 0x1a14805839b0bae0772026c339108d00de1748017046e031411a82dd04a2088402d844b0072007c172803700a6071201bc153004236140388e0f1c3a00cc5c6808703d609bc23283d70f3100860c581bb01660a4c0418db2802f0ba402d844b003e0b9407180af002e088411c8231046a08dc05a8071004200dc149818b01164a3475b403782a60ba42258e8b1d3e07ac0328ced018e067405986bb010249841008e968043112c0108ced06fe17948bb808110ea02ca010c293031634bc05980810bc9005e0578039003e016c17280ed164a005c03e805d00e2008480980908043031c02682e900420a4c0c58f150b8e1adc35c869f08d6393404c81e71e2e12a401b8c650546025a010c15305d2112c74581eb01ce008404c8e31251a09dc73b887502e5039e74f92af0ade138c2d281a3111a1ae474b86f71d5216e419c85950a523e94404407d807203b45928017015e016c00f807d1be233b40638091255e07dc74581eb01de1e6413782771fca039c71840ef85d2008404c8e31251a09dc07991a080fb00e4057801f00b6005c94680ed05d221d4078809110d619f4077807d013238ea077c86b0cfa3b1407685a505d203bc1378ec90b36238c1ae814a81e3330c37a8d0281df21ac957867d03ee3adc2cd81d6802f038c00b92ac815f0ba402d844b00720b947408053016a2c94057928d1d6621d407c805b05ca0ba4054909d248d02d616e81c4815f0ba401c801f00b603b459280991c8e03c434080a983ea3bc2029c1b3136100e601c805b05d2014c76a8275003e2532029c01f00b6014c13a894d0073007c00082e5050a098c01c804d033d0276131828480df007c48f4065a51a21d202cccc305c608e4308405380de007c02d800105d2091402981331de6011c04e8251046e02a4705805900ca3a140a781551c923c1401a827710763c2a04ec0531de6016c099806f003e000417482e30152027412a8005015e382c05a8e850526062c0b782d513dd02d6174800500b6007c5b08144815f16940238d21011a3e2c592865b01723ad41c98db11e06009410880331d0a45c48038f04813b09142fd80651c16037404680b91d6a009410881311d09019605780591d0a2d8482d8eb50312019202cc04702920a4c0c5816f171a28143e6889f0ad6183c0838fde80a701bc68d8d1f00b6052400f8245039a07e411a8759005603bc134808d1c16016402982570bf636c407581310106087c10a8f031d0a062c05a80b30b1e0e547e54059846a1d640778269011a382c01582e502460734037805b0002013402c8b4b04ee0b54724816516c2062c7424059848a02740c58e85200e016204ec42b013a0a8416a816e813b277c5a0858d013903be11a804a813b080c7d9406f800201bc15f809d046a0b8a054c0c701522c94705409d9de6016c099806f057e000453d82931d0a0b8c03782bf003e016c00082e504a22d841418e4902f6075413b86a5024a0744538406f803e016c00082e500de3bcc53d82931d0a027416e8b610506392413b8a66813b29ec1498e85051e0a5468d8d1f02920b8c04e8b611c9209dc102812114ea03bc07b86f30cd6401c35087951e0a045c20b876a80df0b940fc823509d6073402d8149003e00041748a7b0eb200ac07a8e49023e05a4134808d025a01ba0b4caf914cd047e02685fb023d03d613b820514b229d407880f51fa2186c583414583da3922096cb611d0a062c48f41078a4a0eaa037ce0b04ea0b6c37986c300de06b40d5935b1c1d02a676a80cd1b6101be13a81ef037d00e617282850bc200e2032ceb51c16234c724404b80020b8a00fc2e9003e0f1c534804b00ca27e2025c2e9003e29a459283c7009603b416e81b906f9019617282850bc2012c01cc0010b1601ba00fc01f05d200e4056806c8073007c17481272476083a00fc2e9148e023400082e900ca127c0368b61247600e4944801f1ba901960b582e905ca000404683a10152228c91d80fd0cae2d840328637200a375451f8183213901960c9816909420dec03240a9914648ec5b081450071016e17282e91dc2016c2ef8f3b02ee060c75f8dc116c24a2491d812d0606079c51b405b923e0b9402d8dc105d23b845928e1503123afc17282e9025a016c2968dc080b70b946a382e91dc2000405484a7123e04b479e85c906063cec02d8e1503123afc25083a5075e041c161905b08261eec140410785d20b941818f3d0002129c7708f3b1a8e016c70a81891d7e12841d7812d020e16dc3dd905a81530b9417480a9123e04b674a8ee108be061c0468ebe81530b941748ee1019a05fc0d186b70bae04b410e8efd0d6a1a5c35d803300022d8405487c923ee3f94788802b04d2065c04f899c832f20dc79a81c11e7d02a60bf82e311ea4d541108e15016e4994274839306ba3afc79e810320b620dc14680a882ff22e45b088f0825b48640508ebf0106023470a40ed83fa014a069c1b71c8d01be10b812d036a0ba40768079042e04b40da82e902fe034c01d819700de4bd41e34197842648ba0bfc1b501db227445180ed12e904b610b812d05a2065a096c21712c60b64547821712c604b40bf82d9182629ea096c217179a0b6409640d38db229a45b092e72476066458482850076179c0cd8385128a0b44069876517a2165c48d42178e6a084e17280e4841b))) (q (q (ReplayFast.packedGroup 6 0x1ce03982d705a60462039ca5905b205d202ac18100a901168d281bd0db100d6250801b094900a600080350089005e014801680e3079400b406f8416005a034c11b002d01960828016802b005400b405f80d2005a002c005002d006600c801680bb0bfc00b405b8af6005a02cd355002d014e3348016809f286c00b404d91ca005a025c0ab002d007e00f801680934d0c00b40478d8a005a022c4d7002d00f69bd801680733f6400b4037a08e005a01ac595002d00be2b98016805715bc00b40278b82005a011c135026e01cc1034021897a03a2005c13f0015007e2b985e2802f04a45c68017190204bc2fb910122c5005e00b8c7d096204bc00f82cb1691007e3118b6e802f1024258401180020bb2001c7c905c50006037801700720004172800303be009c47a8b610f923f92001c039002e0b9401182e900b6007c00b801100020b940018b6105c607c4723400380b60044001810d04ee007c00082e503c60b8a001c0170042000c5b08e668043016c00b8039036607ac5b08e4c800700840c480c700b60524174801f002e054c015801105ca00bc71d8e6d0206012c3e4905b1fa620dc2118e5d065a00dc0d1900b0e4a1aec01a8003054202c4402403780e601ec161803d1cd61d8c20985fa806b1ae437382af1cdd00be5b08016805734340c487f51a05004601081530072005c0d9801f00b60b941748b6100460ab40088d0d1a5e33646b780c703d600ba011c155200e013c4a54011807207f4172801716c209b42718221004206cc02d82e90046391c7268e67031207ac71d8e6d1fa611042118e5d065a39bc27d863300221d24295402385d2005c5b0805b055a008411c802300720b9411081530366007c01a802b1dd23c5c0c481eb1d923d847e9844108463d3c7b1832f011100ae13b803516c20ab40a9883b005600bc0f58f1c805f09dc017805f08ba11641b2402f806a02ec805402b806a07fa011c0c7019603143088ee6804300e400b81fd00b6000417282e91c0e330c01182dd16c209b46f182770056387c01080c500b221aa015c155007e013c30188fa8047016c01c801705d2381c661800105ca008c5b082e31bc61f2413b8fe5004200ac8038e1e80470314048886a804300d40a9883b1c4d005e01c81fd0042008c676803700b6008c0178e8b03d6011c1748e81002e366406680330896007c6f880450d0a402c2eb926506ba129c2458ea2808b008400082e305d2029443a8023004200e41618049008a01342a7404599da07f40758257008a3aa42da824d066a3a5a024cea106763aa2022c63719da07f412b804d1d3e1d34209403781ba095c05c80bf004e05e2017c02100ba00e2011c0210072017402d802303d607d478e4023805e005c174805b0072008c7cc92ad006e0a4c6d98045030e10e40468eb6808b03346968d29003e0b9417485c70d6a1adc34b85d7008a383c04187d7248a499405084290b1e0d2c10a853b0cfe0eda022c08d04d2064201bc039004641dc137802f002e0ba402d844b003e0aa437186e70d4e1ae405180370b8e0404062808d1b4100de174805b089600e4011907704de0aa437592ad004e0b941ac802f008a008400b81fd003e062c02982570172026401b80c501be387c2db80330092153a029c2e901860374075879900ea21d2011c02f008a008400b82e900b6112c01c81fd003e000412280230bf61ccc12b8559018603ac032810900a6062c06f88750a9e034c0198071034601d691d81da80e3112c35c87bf108d014e2e386b90dce014c1544065808a112c149805d1b663c5421c8e0f006603544478f1c804700bc0228021002e0ba402d844b007207f400f82550ade00dc149805d1b6600cc06680650b8e4dcc35b83270d3e008c2358e4d02b63c5c19d8f1c80cb34bc05f8438806f00bc0228021002e0ba402d844b003e042401b80c500ca0aa437386b9033a062c06f80d3006602642328e1f0676211a032c02f00420004122805394f60b540b7813d0276062c8968203013500de12a803900b6023401b82a904de3f941348086806f1b8c35380a31a0602fa017c021002e0ba402d844b007207f41728d0d00a600bc06e8257015200dc2b780be806f037417490771f324ab41378ed9004e06ac44482a8805f0ba401c805b005e07ac02e8ed8805f0ba46d58033018a00dc022801f00b604247238ef105d23b9c6d58e07010603140198039003e016c17283390f7e3ea42328691213a09bc932924b01323f941ae8ee30e6600bc1804037808a00e40fe801f00b60b9417480eb04ae3bc40fa81091c8e0264774909d06763ea2010c01705d2016c2258039003e0b94110824f04a20b7411c8231046a08dc062803700ca00846838d0b00a636ac76c8e07171a021c53d803303d609bc10a82a900ea1b8c3728697017a175c05b9265061a1c1a010c0c5089600846c280711c1e00cc04381bb03d609bc31b82a90f3201d437184a70d8e02f47c781d9061e386a032c0c502a6112c7408df11b3233b47458033010607ac059863700ca01f425384b903463a8435c86bb0fd60ccc74c8e97041a0bbc276407d864e33b47c784051d3209341948e9680cb00cc342900b0736175c253839324ca0d741fd403785d2005c11b80c502a608d4110805b0896007c01b8e811be236647458e9f0066020c0f580b3009a) (ReplayFast.packedGroup 5 0x11431b402d80da25d2004c035002200d401682b709de3e4c0044035805a055c17380a5000606bc0208035023a06a4072404182ae3e7c32a8623078100d60528003035e00b40ab907d00ee0ba417181e902d6003c24f8035221e0444948402d814a00b400182e70cda06ba016c0a5005a01e4994852d234a0154775402d8b4225d200ac0030149004e8988160801b0f1c5b08008801700fc0d28073034208940c74009807e00b4052400380020b74173800900060274006801324e647c493887730e4e389479e8dd51d4e05c47368f090192002a009c009001d000e16e80090082003c8f8803f05ce000416f8013002a000c0af80750986013a00ac001002a01f2009c2e7000200340048041002603ec3c2815c808301040ab800922f2003a020c2dd05ce0b7c0018009001e43ac8e981c28013004c02682e7008200fc3b9816d0011005600a8026809b00fc026801b22aa0142026c03f00260b9c000800904c61f2416284f502ae41f4026871502fa24da028c0ad014d004e173801300ae19242ed81a70ef245740fd803e8027015c1738001002601443b9806300ce00fc84a8b2d20fa035a033c657002601443b982dd007e0b9c16f806700e20542033c77323e2128403d4063802601443b9803f24b249c40b84013a1d64ad417382dd05be004c00181c280270b9c3b98013034e192201bc03f243a427c99480370215015e07d80e0807f00fc0ac40438002009a01fc04303a6258c02b894d0dc2253401f8665002a0b740008005009a0b1495582e70005015e16a89388087023c0c8403f83220b744a38001001a091c49c40138c4e004c131842f00c6010c86d403d897a00740e49295003a2d8425e86ff0149001e0b580068067059c06d402582d6003a011c2df014a00f432a816b035e06440078013003a19c41bb80a6801f001c0118b6105d20b9c8708025249e003a011c0a5031a001c1738f3d000e0ba40068023029a001c3de8ecf03e600fc019808502fa086c0e580cf04420cdc1969153214e3d6201fd1a51ba9008e003805701f63d82003cd7d00ae049c052800700ce04342fe805721de0f1c03f4007800e2d840404007a34a015c01180d11182001c02b80d10329008e00391a500ae0454111807e800f469402b80a5004603fc1048001118e086c0a380070255008e011805721de0452011c03f035e008c02b80d10256029201fc057010600fc26491a511820644131914900d5008e16e8022807f020c00980a5007e04aa041c0a50272015c0e7803a810304e4052407d9f261dcc176407b814a01d603a894d128e01ec058814305aa24ca03dce1304ee377a03ac1a10ea6)) (q (ReplayFast.packedGroup 4 0x1e006801d000e000c00280190012027c3fa80a5007648ec06881630a8606140c0883f00020b74962801700de002a006c009000600340128059007a009a006c00d0012000c034815b024e00f40f3400d801a0024001800105da0014994806507fd00360048025007a000c021400980120034111800f003600a4882800300020b9c14385e1002600b401384bd004243ac029802b04c9004e001800100360024011801300ba28a2006c00f003600a48828003001a455c927802f0126017c016c00305c600e402484a0805300240d78015078d006e0018001008d0026004801b015a003a00dc0790013260400484f50006008c0048981001e006c8ab8029094900260528b6101b5000e0048031003a00cc001803526524a34016403580660e84004800300620074451400380660294001816a8067002401880c1014900b60048031003a00b44844031806a00cc0528025001e3f248e980fd006202540018636806b2d84019c02500120054052800f05ba027c31b81e101b21b62016c009014a00b425e8003004900b6052800901a200b4093803d006500b600484b9001e0344036400980120b7c0168113028100b600482df0c11004e08580608013029401680030012004c0d881c7038a25042bf867525a6043a016c02d033202940078011214a) (ReplayFast.packedGroup 2 0x7e000c00282df0001001600a800382d60022000c00b0006002400282c30fea02940038011000201f416e90a5001a066499492c500b6007a006c0030a8601cc0c086cb1c0a012c05881a08017000c0048005000e023403e82dd006d001e006800901a2000c003808d004d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24162 : (runProg 6 (evenMask 217) (s24162,get4 s24162 0) p24162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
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
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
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
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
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
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h116 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24162 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4182 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1013 68),(R (R Z4960 u79 79) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2080,(R (R Z5683 u45 45) u109 109),Z2080,Z2080⟩,⟨(R u121 Z2973 121),Z6941,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z175,(R Z4473 u106 106),Z175,Z175⟩,⟨Z1329,(R (R Z5105 u86 86) u106 106),Z1329,Z1329⟩,⟨(R Z2292 u106 106),(R (R Z5834 u45 45) u109 109),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3341,(R (R Z7201 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z422 65),Z4700,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1760 u106 106),(R (R Z5288 u45 45) u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2639,(R (R Z6290 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3651,(R Z7554 u47 47),Z3651,Z3651⟩⟩,⟨⟨(R u30 Z664 30),(R Z4852 u78 78),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1968,(R Z5475 u91 91),Z1968,Z1968⟩,⟨(R u53 Z2809 53),Z6726,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4266,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,(R (R Z5012 u79 79) u106 106),Z1129,Z1129⟩,⟨(R Z2162 u46 46),(R (R Z5731 u45 45) u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3015 57),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z249,(R Z4565 u106 106),Z249,Z249⟩,⟨Z1398,(R (R (R Z5157 u45 45) u86 86) u109 109),Z1398,Z1398⟩,⟨(R (R Z2451 u79 79) u109 109),Z5970,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3415,(R (R Z7286 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4744 u78 78) u79 79),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1815,Z5337,Z1815,Z1815⟩,⟨Z2680,(R (R Z6400 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3725,(R (R Z7642 u64 64) u128 128),Z3725,Z3725⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4878 u45 45) u78 78) u109 109),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z2003 u47 47),Z5521,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2847 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z3978 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4303,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u95 Z1175 95),(R (R (R Z5034 u45 45) u79 79) u109 109),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨Z2233,(R Z5779 u106 106),Z2233,Z2233⟩,⟨(R (R Z3099 u116 116) u128 128),Z7077,(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R Z333 u79 79),Z4604,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1473 u31 31),(R Z5192 u86 86),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2493,(R (R Z6098 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3489,(R Z7384 u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4765 u78 78) u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1853 68),Z5389,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2739 117),(R Z6526 u116 116),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3786,(R Z7806 u116 116),Z3786,Z3786⟩⟩,⟨⟨Z888,(R Z4899 u78 78),Z888,Z888⟩,⟨Z2026,(R (R (R Z5543 u45 45) u106 106) u109 109),Z2026,Z2026⟩,⟨(R (R Z2910 u116 116) u128 128),(R (R Z6838 u64 64) u128 128),(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩,(R Z4040 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4356 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 Z1251 57),(R Z5069 u86 86),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2259,(R (R Z5817 u45 45) u109 109),Z2259,Z2259⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7160 u47 47),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4642 u45 45) u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 (R u95 Z1588 95) 96),Z5232,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6210,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3577,(R (R Z7443 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4812 u78 78) u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1937,Z5412,Z1937,Z1937⟩,⟨(R u53 Z2757 53),(R (R Z6669 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3828,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3828,Z3828⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4922 u79 79) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2056,(R (R Z5564 u45 45) u109 109),Z2056,Z2056⟩,⟨(R u121 Z2941 121),(R Z6899 u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4112 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4193 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1064 117),(R (R (R Z4971 u45 45) u79 79) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2091 57),Z5697,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2979 121),Z6946,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z182 1),Z4498,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1338,(R Z5111 u86 86),Z1338,Z1338⟩,⟨(R (R Z2395 u106 106) u109 109),Z5838,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3355,(R Z7225 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z430 65),Z4722,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1764 u106 106),Z5305,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2661 u116 116),(R (R Z6346 u64 64) u128 128),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3684,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3684,Z3684⟩⟩,⟨⟨Z707,(R (R Z4861 u78 78) u106 106),Z707,Z707⟩,⟨Z1972,(R (R (R Z5482 u45 45) u91 91) u109 109),Z1972,Z1972⟩,⟨(R u53 Z2819 53),Z6736,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4277,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1153 u31 31),(R (R Z5018 u79 79) u106 106),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2210 u47 47),(R Z5759 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3036 121),Z7038,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4572 u106 106),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1415 u32 32),(R (R (R Z5167 u45 45) u86 86) u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2472,Z6006,Z2472,Z2472⟩,⟨Z3424,(R (R (R Z7292 u64 64) u116 116) u128 128),Z3424,Z3424⟩⟩,⟨⟨Z514,(R (R Z4749 u78 78) u79 79),Z514,Z514⟩,⟨(R u4 Z1822 4),Z5357,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2689,(R (R Z6445 u64 64) u128 128),Z2689,Z2689⟩,⟨Z3732,(R (R Z7677 u64 64) u128 128),Z3732,Z3732⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z4882 u45 45) u78 78) u109 109),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z2008,Z5528,Z2008,Z2008⟩,⟨Z2871,(R Z6791 u116 116),Z2871,Z2871⟩,(R Z4002 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4316 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1203 u32 32),(R Z5045 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2238,(R Z5785 u106 106),Z2238,Z2238⟩,⟨(R (R Z3103 u116 116) u128 128),(R (R Z7094 u64 64) u128 128),(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z340 4),Z4615,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u30 Z1506 30),(R (R Z5200 u45 45) u109 109),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2502,Z6114,Z2502,Z2502⟩,⟨Z3501,(R (R Z7391 u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨(R u4 Z563 4),(R Z4787 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1871,(R (R Z5393 u45 45) u109 109),Z1871,Z1871⟩,⟨(R u117 Z2743 117),(R Z6614 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3793,(R (R (R Z7817 u64 64) u116 116) u128 128),Z3793,Z3793⟩⟩,⟨⟨(R Z915 u86 86),(R Z4903 u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2030,(R Z5548 u106 106),Z2030,Z2030⟩,⟨(R u57 Z2928 57),(R (R Z6868 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4058 u79 79)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4364 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1279 121),(R Z5077 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2267,(R (R Z5822 u45 45) u109 109),Z2267,Z2267⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7168 u46 46) u116 116),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u68 Z378 68),Z4657,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5252,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2582,(R (R Z6229 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3585,(R (R Z7482 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4824 u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R Z1949 u46 46),(R Z5429 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2761 53),(R Z6682 u116 116),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3835,(R (R (R (R Z7852 u47 47) u64 64) u116 116) u128 128),Z3835,Z3835⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4929 u45 45) u79 79) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2064,Z5573,Z2064,Z2064⟩,⟨(R u121 Z2945 121),Z6911,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4129 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4216 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,(R Z4977 u79 79),Z1077,Z1077⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R (R Z5709 u45 45) u106 106) u109 109),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z3001 57),(R (R Z6981 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4521 u45 45) u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1344,(R Z5127 u86 86),Z1344,Z1344⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5859,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3375,Z7243,Z3375,Z3375⟩⟩,⟨⟨Z461,(R (R Z4735 u78 78) u79 79),Z461,Z461⟩,⟨Z1782,(R Z5325 u91 91),Z1782,Z1782⟩,⟨Z2668,Z6358,Z2668,Z2668⟩,⟨Z3696,(R (R Z7587 u64 64) u128 128),Z3696,Z3696⟩⟩,⟨⟨(R (R Z731 u31 31) u47 47),(R (R Z4867 u78 78) u106 106),(R (R Z731 u31 31) u47 47),(R (R Z731 u31 31) u47 47)⟩,⟨Z1976,(R (R (R Z5486 u45 45) u91 91) u109 109),Z1976,Z1976⟩,⟨(R u117 Z2833 117),(R Z6746 u116 116),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4285,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u95 Z1157 95),(R Z5025 u79 79),(R u95 Z1157 95),(R u95 Z1157 95)⟩,⟨(R Z2215 u47 47),(R (R (R Z5764 u45 45) u106 106) u109 109),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3052,(R (R Z7052 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z301,(R Z4582 u106 106),Z301,Z301⟩,⟨(R Z1420 u32 32),(R (R (R Z5171 u45 45) u86 86) u109 109),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6028 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3462,(R Z7304 u47 47),Z3462,Z3462⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4754 u78 78) u86 86),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u4 Z1831 4),Z5371,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2722 53),(R Z6478 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3762,(R (R (R Z7687 u64 64) u116 116) u128 128),Z3762,Z3762⟩⟩,⟨⟨Z833,(R Z4889 u78 78),Z833,Z833⟩,⟨Z2012,(R Z5532 u106 106),Z2012,Z2012⟩,⟨(R Z2883 u64 64),(R (R Z6805 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R (R Z4018 u45 45) u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4329 u91 91) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z1217 96),(R Z5052 u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2242,(R (R Z5792 u45 45) u109 109),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7117 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4629 u45 45) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u30 Z1510 30),(R Z5220 u91 91),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2506 u128 128),Z6146,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3539,(R (R (R Z7397 u64 64) u116 116) u128 128),Z3539,Z3539⟩⟩,⟨⟨(R u68 Z577 68),(R Z4793 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u117 Z1900 117),Z5401,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2748 117),Z6634,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3801,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3801,Z3801⟩⟩,⟨⟨Z928,(R (R Z4909 u79 79) u86 86),Z928,Z928⟩,⟨Z2039,Z5556,Z2039,Z2039⟩,⟨(R u121 Z2932 121),(R (R Z6879 u46 46) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4065 u79 79)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4393,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1290,(R Z5084 u86 86),Z1290,Z1290⟩,⟨Z2275,(R (R Z5826 u45 45) u109 109),Z2275,Z2275⟩,⟨(R u95 Z3256 95),Z7177,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u1 Z389 1),Z4678,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1694 65),Z5267,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2607 u116 116),Z6250,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3594,(R (R (R Z7488 u64 64) u116 116) u128 128),Z3594,Z3594⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4840 u78 78),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1957,(R (R (R Z5456 u45 45) u91 91) u109 109),Z1957,Z1957⟩,⟨(R u117 Z2781 117),(R (R Z6694 u46 46) u116 116),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3854⟩,⟨⟨(R u4 Z986 4),(R Z4938 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2070,Z5582,Z2070,Z2070⟩,⟨(R u57 Z2949 57),(R (R Z6916 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4142 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4248,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,(R (R (R Z5004 u45 45) u79 79) u109 109),Z1088,Z1088⟩,⟨(R Z2157 u46 46),(R (R Z5727 u45 45) u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3011 57),(R (R Z7015 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4551,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1363 u31 31),(R (R (R (R Z5149 u45 45) u86 86) u106 106) u109 109),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2435,Z5869,Z2435,Z2435⟩,⟨Z3385,(R (R Z7277 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z469,(R (R Z4740 u78 78) u79 79),Z469,Z469⟩,⟨Z1805,Z5331,Z1805,Z1805⟩,⟨Z2675,(R Z6394 u116 116),Z2675,Z2675⟩,⟨Z3713,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3713,Z3713⟩⟩,⟨⟨Z762,(R Z4873 u78 78),Z762,Z762⟩,⟨Z1990,(R Z5502 u91 91),Z1990,Z1990⟩,⟨(R u117 Z2843 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4291,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u95 Z1164 95),(R (R (R Z5030 u45 45) u79 79) u109 109),(R u95 Z1164 95),(R u95 Z1164 95)⟩,⟨Z2224,(R Z5770 u106 106),Z2224,Z2224⟩,⟨(R Z3075 u64 64),(R Z7066 u116 116),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4590 u45 45) u109 109),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1438 96),(R Z5178 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2485,Z6042,Z2485,Z2485⟩,⟨Z3471,(R Z7340 u47 47),Z3471,Z3471⟩⟩,⟨⟨Z546,(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109),Z546,Z546⟩,⟨(R u4 Z1837 4),Z5384,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3778,(R (R Z7726 u64 64) u128 128),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z849 65),(R Z4894 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2021,Z5539,Z2021,Z2021⟩,⟨(R (R Z2906 u116 116) u128 128),(R Z6827 u116 116),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4346 u91 91),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1235,(R Z5057 u86 86),Z1235,Z1235⟩,⟨Z2253,Z5808,Z2253,Z2253⟩,⟨Z3158,(R Z7150 u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4635 u45 45) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u30 Z1520 30),(R (R Z5227 u45 45) u109 109),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6168 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3546,(R (R Z7422 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4799 u78 78) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u117 Z1913 117),Z5407,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2753,Z6654,Z2753,Z2753⟩,⟨Z3809,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3809,Z3809⟩⟩,⟨⟨Z942,(R (R Z4918 u79 79) u86 86),Z942,Z942⟩,⟨Z2050,(R (R Z5560 u45 45) u109 109),Z2050,Z2050⟩,⟨(R u121 Z2936 121),Z6886,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R (R Z4089 u45 45) u79 79) u109 109)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4410,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1302,(R (R (R Z5092 u86 86) u91 91) u106 106),Z1302,Z1302⟩,⟨Z2287,(R (R Z5830 u45 45) u109 109),Z2287,Z2287⟩,⟨Z3331,Z7191,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z398 1),Z4690,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1726,Z5284,Z1726,Z1726⟩,⟨Z2613,Z6273,Z2613,Z2613⟩,⟨Z3633,(R (R Z7511 u64 64) u128 128),Z3633,Z3633⟩⟩,⟨⟨Z657,(R Z4845 u78 78),Z657,Z657⟩,⟨Z1963,(R (R (R (R Z5465 u45 45) u91 91) u106 106) u109 109),Z1963,Z1963⟩,⟨(R u117 Z2787 117),(R (R (R Z6705 u47 47) u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3861⟩,⟨⟨(R u68 Z1002 68),(R Z4950 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2076,(R (R (R Z5664 u45 45) u106 106) u109 109),Z2076,Z2076⟩,⟨(R u57 Z2953 57),(R (R Z6931 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4166 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4186 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1027 53),(R (R Z4964 u79 79) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2081,(R (R Z5684 u45 45) u109 109),Z2081,Z2081⟩,⟨(R u121 Z2974 121),(R Z6942 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4474 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1335 u94 94),(R Z5106 u86 86),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2293,(R (R Z5835 u45 45) u109 109),Z2293,Z2293⟩,⟨Z3351,Z7202,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z424 65),Z4704,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1761,(R (R Z5289 u45 45) u109 109),Z1761,Z1761⟩,⟨Z2658,(R (R Z6292 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3675,(R (R Z7556 u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨(R u30 Z666 30),(R Z4855 u78 78),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1969,(R Z5478 u91 91),Z1969,Z1969⟩,⟨(R u53 Z2810 53),(R Z6728 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4269,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1135,(R (R (R (R Z5013 u45 45) u79 79) u106 106) u109 109),Z1135,Z1135⟩,⟨Z2189,Z5750,Z2189,Z2189⟩,⟨(R u121 Z3026 121),(R (R Z7034 u47 47) u116 116),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z250,(R Z4566 u106 106),Z250,Z250⟩,⟨Z1403,(R Z5159 u86 86),Z1403,Z1403⟩,⟨(R Z2452 u79 79),Z5974,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3417,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4746 u78 78) u79 79),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1816,Z5338,Z1816,Z1816⟩,⟨Z2681,Z6422,Z2681,Z2681⟩,⟨Z3726,(R Z7665 u116 116),Z3726,Z3726⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4879 u45 45) u78 78) u109 109),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2004,(R (R Z5524 u45 45) u109 109),Z2004,Z2004⟩,⟨(R u117 Z2848 117),Z6785,(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R (R Z3980 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4306,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1178,(R (R (R Z5035 u45 45) u79 79) u109 109),Z1178,Z1178⟩,⟨Z2234,(R Z5780 u106 106),Z2234,Z2234⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z7078 u46 46),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨Z334,Z4606,Z334,Z334⟩,⟨(R u95 Z1487 95),Z5194,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2495,(R (R Z6100 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3491,(R Z7385 u47 47),Z3491,Z3491⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4766 u78 78) u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u68 Z1857 68),(R (R Z5390 u45 45) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),(R (R Z6529 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3787,(R Z7810 u116 116),Z3787,Z3787⟩⟩,⟨⟨(R Z911 u86 86),(R Z4900 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2027,(R Z5544 u106 106),Z2027,Z2027⟩,⟨(R (R Z2911 u116 116) u128 128),(R Z6861 u116 116),(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩,(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4360 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1268 121),(R Z5071 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2261,(R (R Z5819 u45 45) u109 109),Z2261,Z2261⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7162 u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4645 u45 45) u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u95 (R (R Z1605 u79 79) u91 91) 95),Z5233,(R u95 (R (R Z1605 u79 79) u91 91) 95),(R u95 (R (R Z1605 u79 79) u91 91) 95)⟩,⟨Z2560,Z6214,Z2560,Z2560⟩,⟨Z3581,(R (R Z7467 u64 64) u128 128),Z3581,Z3581⟩⟩,⟨⟨Z599,(R (R (R Z4818 u45 45) u78 78) u109 109),Z599,Z599⟩,⟨Z1940,Z5414,Z1940,Z1940⟩,⟨(R u53 Z2758 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3829,(R (R (R Z7848 u64 64) u116 116) u128 128),Z3829,Z3829⟩⟩,⟨⟨(R Z969 u91 91),(R Z4923 u79 79),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2058,(R (R Z5565 u45 45) u109 109),Z2058,Z2058⟩,⟨(R u121 Z2942 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4116 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4198,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1067 117),(R Z4973 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2093 57),Z5700,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2981 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z186 1),Z4510,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1339 u94 94),(R Z5112 u86 86),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5851,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3357,(R (R Z7226 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z431 65),Z4730,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1765,Z5306,Z1765,Z1765⟩,⟨(R Z2663 u116 116),(R (R Z6347 u64 64) u128 128),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3686,(R (R (R Z7566 u64 64) u116 116) u128 128),Z3686,Z3686⟩⟩,⟨⟨Z710,(R (R Z4864 u78 78) u106 106),Z710,Z710⟩,⟨Z1973,(R (R (R Z5483 u45 45) u91 91) u109 109),Z1973,Z1973⟩,⟨(R u53 Z2820 53),Z6740,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4278,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1154 u31 31),(R (R Z5019 u79 79) u106 106),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2212 u47 47),(R Z5760 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3037 121),Z7042,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4574 u106 106),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R Z1417 u32 32),(R (R (R Z5168 u45 45) u86 86) u109 109),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6010,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3425,Z7296,Z3425,Z3425⟩⟩,⟨⟨Z515,(R (R Z4750 u78 78) u79 79),Z515,Z515⟩,⟨(R u4 Z1825 4),Z5358,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2690,(R (R Z6446 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3756,(R (R Z7681 u64 64) u128 128),Z3756,Z3756⟩⟩,⟨⟨Z811,(R Z4883 u78 78),Z811,Z811⟩,⟨Z2009,Z5529,Z2009,Z2009⟩,⟨Z2878,(R (R Z6792 u64 64) u128 128),Z2878,Z2878⟩,(R Z4014 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4324 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1208 u32 32),(R Z5046 u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2239,(R Z5786 u106 106),Z2239,Z2239⟩,⟨(R (R Z3104 u116 116) u128 128),Z7100,(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z341 4),Z4619,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u30 Z1507 30),Z5206,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2503 u128 128),Z6122,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3503,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨(R u4 Z564 4),(R Z4790 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u53 Z1874 53),(R (R Z5394 u45 45) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),(R Z6623 u116 116),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3795,(R Z7821 u116 116),Z3795,Z3795⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z4905 u79 79) u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2032,(R Z5549 u106 106),Z2032,Z2032⟩,⟨(R u57 Z2929 57),(R (R Z6873 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4060 u79 79)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4385,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1280 121),(R (R Z5078 u86 86) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2268,(R (R Z5823 u45 45) u109 109),Z2268,Z2268⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4665,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1649 96),Z5256,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2585,(R (R Z6230 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3586,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3586,Z3586⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4825 u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1951,(R (R (R Z5446 u45 45) u91 91) u109 109),Z1951,Z1951⟩,⟨(R u53 Z2762 53),(R (R Z6685 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3837⟩,⟨⟨(R u4 Z978 4),(R Z4933 u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2066,Z5574,Z2066,Z2066⟩,⟨Z2946,Z6912,Z2946,Z2946⟩,(R (R Z4130 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4222 u45 45) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,(R Z4978 u79 79),Z1082,Z1082⟩,⟨Z2138,(R Z5715 u106 106),Z2138,Z2138⟩,⟨(R u57 Z3002 57),(R Z6989 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4522 u45 45) u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1349,(R (R (R Z5130 u45 45) u86 86) u109 109),Z1349,Z1349⟩,⟨(R (R Z2400 u78 78) u106 106),Z5860,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3376,(R Z7245 u47 47),Z3376,Z3376⟩⟩,⟨⟨Z462,(R (R (R Z4736 u78 78) u79 79) u91 91),Z462,Z462⟩,⟨Z1787,Z5328,Z1787,Z1787⟩,⟨Z2671,Z6378,Z2671,Z2671⟩,⟨Z3707,(R Z7610 u116 116),Z3707,Z3707⟩⟩,⟨⟨Z758,(R (R (R Z4868 u45 45) u78 78) u109 109),Z758,Z758⟩,⟨Z1977,(R (R (R Z5487 u45 45) u91 91) u109 109),Z1977,Z1977⟩,⟨(R u117 Z2834 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4286,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1158,(R Z5026 u79 79),Z1158,Z1158⟩,⟨Z2219,(R (R (R Z5765 u45 45) u106 106) u109 109),Z2219,Z2219⟩,⟨Z3072,Z7060,Z3072,Z3072⟩⟩,⟨⟨Z302,(R Z4583 u106 106),Z302,Z302⟩,⟨(R u96 Z1431 96),(R Z5172 u86 86),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2481,Z6030,Z2481,Z2481⟩,⟨Z3465,(R (R Z7306 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4757 u78 78) u86 86),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u4 Z1833 4),(R (R (R Z5374 u45 45) u106 106) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),(R (R Z6489 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3763,(R (R Z7711 u64 64) u128 128),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z840 65),(R Z4890 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2013,(R (R Z5534 u45 45) u109 109),Z2013,Z2013⟩,⟨(R Z2884 u64 64),(R (R Z6817 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R (R (R Z4019 u45 45) u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R (R Z4338 u45 45) u91 91) u109 109),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u96 Z1226 96),(R Z5054 u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2243,(R (R Z5793 u45 45) u109 109),Z2243,Z2243⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7127 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4630 u45 45) u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u30 Z1517 30),Z5224,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6150,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3540,Z7398,Z3540,Z3540⟩⟩,⟨⟨(R u68 Z580 68),(R Z4794 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u117 Z1903 117),Z5403,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2750 117),(R Z6642 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3803,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3803,Z3803⟩⟩,⟨⟨Z935,(R (R (R Z4911 u79 79) u86 86) u106 106),Z935,Z935⟩,⟨Z2044,Z5557,Z2044,Z2044⟩,⟨(R u121 Z2933 121),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4067 u79 79)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4397,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1291,(R Z5086 u86 86),Z1291,Z1291⟩,⟨Z2276,(R (R Z5827 u45 45) u109 109),Z2276,Z2276⟩,⟨(R u95 Z3257 95),Z7182,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u1 Z392 1),Z4680,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1698 65),(R (R (R Z5269 u45 45) u106 106) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u116 116),Z6266,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3601,(R (R Z7500 u64 64) u128 128),Z3601,Z3601⟩⟩,⟨⟨Z653,(R (R (R Z4841 u45 45) u78 78) u109 109),Z653,Z653⟩,⟨Z1959,(R Z5458 u91 91),Z1959,Z1959⟩,⟨(R u117 Z2782 117),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3858⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4944 u45 45) u79 79) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2071,Z5583,Z2071,Z2071⟩,⟨(R u57 Z2950 57),Z6921,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R (R Z4157 u45 45) u86 86) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4250,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u30 Z1090 30),(R Z5007 u79 79),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2159 u46 46),(R (R Z5728 u45 45) u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3012 57),(R (R Z7021 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4554 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1364 u31 31),(R (R Z5153 u86 86) u106 106),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2444,Z5958,Z2444,Z2444⟩,⟨Z3386,(R Z7279 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4741 u78 78) u79 79) u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1808,(R (R Z5332 u45 45) u109 109),Z1808,Z1808⟩,⟨Z2677,(R (R Z6397 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3718,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3718,Z3718⟩⟩,⟨⟨Z773,(R Z4875 u78 78),Z773,Z773⟩,⟨(R Z1998 u47 47),(R Z5504 u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2844 117),(R Z6775 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z3914 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4294,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1165,(R (R (R Z5031 u45 45) u79 79) u109 109),Z1165,Z1165⟩,⟨Z2225,(R Z5774 u106 106),Z2225,Z2225⟩,⟨Z3076,(R (R Z7067 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R Z329 u79 79),Z4593,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u96 Z1439 96),(R Z5183 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2487,Z6078,Z2487,Z2487⟩,⟨Z3472,(R (R Z7342 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4761 u78 78) u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1838 4),Z5385,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2736 53),Z6506,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3780,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3780,Z3780⟩⟩,⟨⟨Z864,(R Z4895 u78 78),Z864,Z864⟩,⟨Z2023,Z5540,Z2023,Z2023⟩,⟨(R (R Z2907 u116 116) u128 128),(R (R Z6828 u64 64) u128 128),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩,(R Z4034 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4348 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u57 Z1239 57),(R Z5059 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,Z5811,Z2254,Z2254⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7151 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4637 u45 45) u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R u30 Z1521 30) u32 32),Z5228,(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6170,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3550,(R Z7431 u47 47),Z3550,Z3550⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1919 u109 109),Z5408,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2754 53),(R Z6658 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3823,(R (R (R Z7842 u64 64) u116 116) u128 128),Z3823,Z3823⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4919 u79 79) u86 86),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2052,(R (R Z5561 u45 45) u109 109),Z2052,Z2052⟩,⟨(R u121 Z2937 121),Z6896,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R (R Z4092 u45 45) u79 79) u109 109)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4414,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u30 Z1305 30),(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2289 u106 106),(R (R Z5831 u45 45) u109 109),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3335,Z7196,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z415 65),Z4692,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1729,(R (R Z5285 u45 45) u109 109),Z1729,Z1729⟩,⟨Z2623,Z6274,Z2623,Z2623⟩,⟨Z3639,Z7514,Z3639,Z3639⟩⟩,⟨⟨(R u30 Z658 30),(R Z4846 u78 78),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1964,(R (R Z5466 u91 91) u106 106),Z1964,Z1964⟩,⟨Z2806,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2806,Z2806⟩,Z3863⟩,⟨⟨(R u68 Z1004 68),(R Z4951 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2077,(R Z5671 u106 106),Z2077,Z2077⟩,⟨(R u57 Z2954 57),Z6933,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4172 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4189,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1032 53),(R (R Z4965 u79 79) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2082,(R (R Z5685 u45 45) u109 109),Z2082,Z2082⟩,⟨(R u121 Z2976 121),(R Z6943 u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u1 Z180 1),Z4478,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1336 u94 94),(R (R (R Z5107 u45 45) u86 86) u109 109),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2294 u106 106),(R (R Z5836 u45 45) u109 109),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3352,(R (R Z7214 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z427 65),Z4707,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1762 u106 106),(R (R Z5290 u45 45) u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2659,(R Z6342 u116 116),Z2659,Z2659⟩,⟨Z3677,(R (R Z7560 u64 64) u128 128),Z3677,Z3677⟩⟩,⟨⟨(R u30 Z669 30),(R Z4857 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1970,(R Z5480 u91 91),Z1970,Z1970⟩,⟨(R u53 Z2817 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4270,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1141,(R (R Z5014 u79 79) u106 106),Z1141,Z1141⟩,⟨Z2191,(R (R (R Z5753 u45 45) u106 106) u109 109),Z2191,Z2191⟩,⟨(R u121 Z3027 121),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z254,(R Z4567 u106 106),Z254,Z254⟩,⟨Z1404,(R (R (R Z5165 u45 45) u86 86) u109 109),Z1404,Z1404⟩,⟨(R (R Z2453 u79 79) u109 109),Z5986,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3418,(R (R Z7290 u47 47) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z493,(R (R Z4747 u78 78) u79 79),Z493,Z493⟩,⟨Z1817,Z5339,Z1817,Z1817⟩,⟨Z2683,Z6426,Z2683,Z2683⟩,⟨Z3727,(R (R Z7666 u64 64) u128 128),Z3727,Z3727⟩⟩,⟨⟨(R u96 Z803 96),(R (R (R Z4880 u45 45) u78 78) u109 109),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2005,Z5525,Z2005,Z2005⟩,⟨Z2859,(R Z6789 u46 46),Z2859,Z2859⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4310,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1182,(R Z5042 u79 79),Z1182,Z1182⟩,⟨Z2236,(R Z5781 u106 106),Z2236,Z2236⟩,⟨(R Z3101 u128 128),(R Z7079 u47 47),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z335 4),Z4608,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1498 u94 94),Z5196,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2498,Z6106,Z2498,Z2498⟩,⟨Z3495,(R (R Z7387 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4767 u78 78) u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u68 Z1859 68),(R (R Z5391 u45 45) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3789,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3789,Z3789⟩⟩,⟨⟨(R Z913 u86 86),(R Z4901 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2028,(R Z5545 u106 106),Z2028,Z2028⟩,⟨(R u57 Z2917 57),(R (R Z6862 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4362 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1270 121),(R (R Z5073 u86 86) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2264,(R (R Z5820 u45 45) u109 109),Z2264,Z2264⟩,⟨Z3211,(R Z7165 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4646 u45 45) u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5248 u106 106),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2576,(R Z6222 u47 47),Z2576,Z2576⟩,⟨Z3582,(R Z7475 u46 46),Z3582,Z3582⟩⟩,⟨⟨Z602,(R Z4822 u78 78),Z602,Z602⟩,⟨(R Z1945 u46 46),Z5417,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2759 53),(R Z6673 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3830,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3830,Z3830⟩⟩,⟨⟨Z970,(R (R Z4927 u79 79) u106 106),Z970,Z970⟩,⟨Z2059,Z5568,Z2059,Z2059⟩,⟨(R u121 Z2943 121),Z6906,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4122 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4200,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1069 117),(R Z4975 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2123 121),Z5704,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2999,Z6964,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z202 65),(R Z4513 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1340 u94 94),(R Z5113 u86 86),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z5855,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3359,(R Z7235 u47 47),Z3359,Z3359⟩⟩,⟨⟨Z440,(R (R (R Z4733 u78 78) u79 79) u86 86),Z440,Z440⟩,⟨Z1770,(R Z5313 u91 91),Z1770,Z1770⟩,⟨Z2665,(R (R Z6348 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3691,(R Z7576 u116 116),Z3691,Z3691⟩⟩,⟨⟨Z716,(R (R Z4865 u78 78) u106 106),Z716,Z716⟩,⟨Z1974,(R (R (R Z5484 u45 45) u91 91) u109 109),Z1974,Z1974⟩,⟨(R u53 Z2821 53),(R Z6744 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4281 u45 45) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1155 u31 31),(R (R Z5020 u79 79) u106 106),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2213,(R (R (R Z5761 u45 45) u106 106) u109 109),Z2213,Z2213⟩,⟨(R u121 Z3039 121),(R Z7049 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4579 u106 106),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1418,(R (R (R Z5169 u45 45) u86 86) u109 109),Z1418,Z1418⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6022 u116 116),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3427,Z7301,Z3427,Z3427⟩⟩,⟨⟨Z517,(R (R Z4752 u78 78) u86 86),Z517,Z517⟩,⟨(R u4 Z1827 4),Z5362,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2692,(R (R Z6447 u64 64) u128 128),Z2692,Z2692⟩,⟨Z3758,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3758,Z3758⟩⟩,⟨⟨(R u1 Z814 1),(R Z4885 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2010,Z5530,Z2010,Z2010⟩,⟨(R Z2880 u64 64),Z6795,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4325 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1213 96),(R Z5048 u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2240,(R Z5787 u106 106),Z2240,Z2240⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7106 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4625 u45 45) u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u30 Z1508 30),(R (R (R Z5214 u45 45) u91 91) u109 109),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R Z2504 u128 128),Z6126,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3536,(R (R Z7395 u47 47) u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4791 u45 45) u78 78) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u53 Z1883 53),(R (R Z5395 u45 45) u109 109),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2745 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3797,(R (R Z7822 u64 64) u128 128),Z3797,Z3797⟩⟩,⟨⟨Z917,(R (R (R Z4906 u79 79) u86 86) u91 91),Z917,Z917⟩,⟨Z2033,(R Z5550 u106 106),Z2033,Z2033⟩,⟨(R u121 Z2930 121),(R Z6874 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4061 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4389 u45 45) u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1282 u91 91),(R (R (R Z5080 u45 45) u86 86) u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2273,(R (R Z5824 u45 45) u109 109),Z2273,Z2273⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z7171 u47 47) u64 64) u128 128),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z384,Z4674,Z384,Z384⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z5260 u45 45) u109 109),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2605,(R (R Z6232 u64 64) u128 128),Z2605,Z2605⟩,⟨Z3591,(R (R Z7486 u47 47) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4838 u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1952,(R Z5452 u91 91),Z1952,Z1952⟩,⟨(R u53 Z2763 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3839⟩,⟨⟨(R u4 Z980 4),(R Z4934 u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2067,Z5575,Z2067,Z2067⟩,⟨(R u57 Z2947 57),(R Z6913 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4132 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4229,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u30 Z1084 30),(R (R (R Z4994 u45 45) u79 79) u109 109),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2151,Z5723,Z2151,Z2151⟩,⟨(R u57 Z3003 57),(R (R Z6991 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4529,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1350,(R Z5144 u86 86),Z1350,Z1350⟩,⟨Z2432,Z5864,Z2432,Z2432⟩,⟨Z3378,(R (R Z7247 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z464,(R (R Z4737 u78 78) u79 79),Z464,Z464⟩,⟨Z1789,Z5329,Z1789,Z1789⟩,⟨Z2672,Z6382,Z2672,Z2672⟩,⟨Z3708,(R (R Z7622 u64 64) u128 128),Z3708,Z3708⟩⟩,⟨⟨Z759,(R Z4870 u78 78),Z759,Z759⟩,⟨Z1981,(R Z5492 u91 91),Z1981,Z1981⟩,⟨(R u117 Z2835 117),(R Z6760 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4289,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u95 Z1160 95),(R Z5028 u79 79),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z2220,(R (R (R Z5766 u45 45) u106 106) u109 109),Z2220,Z2220⟩,⟨(R Z3073 u64 64),(R Z7064 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z303,(R Z4586 u106 106),Z303,Z303⟩,⟨(R u96 Z1432 96),(R Z5174 u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2482,Z6034,Z2482,Z2482⟩,⟨Z3469,(R (R Z7319 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z4758 u78 78) u86 86) u106 106),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u4 Z1834 4),(R Z5378 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3775,(R (R Z7717 u64 64) u128 128),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z843 65),(R Z4891 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2014,Z5535,Z2014,Z2014⟩,⟨Z2895,Z6818,Z2895,Z2895⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4344 u91 91),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u96 Z1228 96),(R Z5055 u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2245,(R (R Z5794 u45 45) u109 109),Z2245,Z2245⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7147,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4633 u45 45) u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u30 Z1518 30),(R Z5225 u106 106),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6162 u116 116),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3542,(R (R Z7410 u64 64) u128 128),Z3542,Z3542⟩⟩,⟨⟨(R u68 Z581 68),(R Z4795 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u117 Z1907 117),Z5404,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),(R Z6646 u116 116),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3806,(R (R (R Z7832 u64 64) u116 116) u128 128),Z3806,Z3806⟩⟩,⟨⟨Z938,(R (R (R (R Z4913 u45 45) u79 79) u86 86) u109 109),Z938,Z938⟩,⟨Z2045,Z5558,Z2045,Z2045⟩,⟨(R u121 Z2934 121),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4068 u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4398,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u30 Z1299 30),(R Z5087 u86 86),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2278,(R (R Z5828 u45 45) u109 109),Z2278,Z2278⟩,⟨(R Z3258 u128 128),(R Z7184 u46 46),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u1 Z395 1),Z4682,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1712,(R Z5275 u106 106),Z1712,Z1712⟩,⟨(R Z2610 u116 116),Z6269,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3613,Z7501,Z3613,Z3613⟩⟩,⟨⟨Z654,(R Z4842 u78 78),Z654,Z654⟩,⟨Z1961,(R Z5462 u91 91),Z1961,Z1961⟩,⟨(R u117 Z2784 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3859⟩,⟨⟨(R u4 Z990 4),(R Z4946 u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2072,Z5584,Z2072,Z2072⟩,⟨(R u57 Z2951 57),Z6926,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R (R Z4158 u45 45) u86 86) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4254 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u30 Z1093 30),(R Z5009 u79 79),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2160,(R (R Z5729 u45 45) u109 109),Z2160,Z2160⟩,⟨(R u57 Z3013 57),(R (R Z7026 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4557 u45 45) u106 106) u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1367 u31 31),(R (R Z5154 u86 86) u106 106),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R Z2449 u79 79) u109 109),Z5962,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3412,(R Z7280 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4742 u78 78) u79 79),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1813,Z5333,Z1813,Z1813⟩,⟨Z2678,(R (R Z6398 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3719,(R (R (R Z7632 u64 64) u116 116) u128 128),Z3719,Z3719⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4876 u45 45) u78 78) u109 109),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z2001 u47 47),(R Z5505 u91 91),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2845 117),(R Z6776 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z3934 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4298,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u95 Z1169 95),(R (R (R Z5032 u45 45) u79 79) u109 109),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2226,(R Z5775 u106 106),Z2226,Z2226⟩,⟨(R Z3078 u64 64),Z7071,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z330,Z4597,Z330,Z330⟩,⟨(R Z1444 u91 91),(R Z5184 u86 86),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2489,Z6082,Z2489,Z2489⟩,⟨Z3475,(R Z7349 u46 46),Z3475,Z3475⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4762 u78 78) u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1848 68),Z5386,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2737 117),Z6510,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3782,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3782,Z3782⟩⟩,⟨⟨Z882,(R Z4896 u78 78),Z882,Z882⟩,⟨Z2024,Z5541,Z2024,Z2024⟩,⟨(R Z2908 u116 116),Z6831,(R Z2908 u116 116),(R Z2908 u116 116)⟩,(R Z4038 u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4352 u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u57 Z1242 57),(R Z5061 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2256,Z5814,Z2256,Z2256⟩,⟨(R Z3205 u128 128),(R (R Z7157 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4638 u45 45) u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 (R u95 Z1581 95) 96),Z5229,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6174,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3574,(R (R Z7433 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4810 u78 78) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1924,Z5409,Z1924,Z1924⟩,⟨(R u53 Z2755 53),(R Z6662 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3826,(R (R Z7844 u46 46) u116 116),Z3826,Z3826⟩⟩,⟨⟨Z966,(R (R Z4920 u79 79) u86 86),Z966,Z966⟩,⟨Z2053,(R (R Z5562 u45 45) u109 109),Z2053,Z2053⟩,⟨(R u121 Z2938 121),(R Z6897 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4100 u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4418,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1322,(R (R Z5100 u86 86) u91 91),Z1322,Z1322⟩,⟨(R Z2290 u106 106),(R (R Z5832 u45 45) u109 109),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3337,(R Z7198 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z418 65),Z4694,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1735,(R (R Z5286 u45 45) u109 109),Z1735,Z1735⟩,⟨Z2634,(R Z6286 u116 116),Z2634,Z2634⟩,⟨Z3642,(R (R Z7521 u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨(R u30 Z660 30),(R Z4848 u78 78),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1965,(R (R Z5471 u91 91) u106 106),Z1965,Z1965⟩,⟨(R u53 Z2807 53),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3866⟩,⟨⟨(R u68 Z1008 68),(R (R Z4952 u79 79) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2078,(R (R Z5672 u45 45) u109 109),Z2078,Z2078⟩,⟨(R u57 Z2955 57),Z6935,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4174 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4190,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1038 53),(R (R Z4969 u79 79) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2086 57),(R (R Z5686 u45 45) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2977 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4482 u45 45) u109 109),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1337 u94 94),(R Z5108 u86 86),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2388,(R (R Z5837 u45 45) u109 109),Z2388,Z2388⟩,⟨Z3353,Z7220,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z428 65),Z4718,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1763 u106 106),(R (R Z5291 u45 45) u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2660 u116 116),(R (R Z6345 u64 64) u128 128),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3682,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3682,Z3682⟩⟩,⟨⟨Z706,(R (R (R (R Z4860 u45 45) u78 78) u106 106) u109 109),Z706,Z706⟩,⟨Z1971,(R (R (R Z5481 u45 45) u91 91) u109 109),Z1971,Z1971⟩,⟨(R u53 Z2818 53),Z6732,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4274 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1151 u31 31),(R (R Z5017 u79 79) u106 106),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2198,(R Z5757 u106 106),Z2198,Z2198⟩,⟨(R u121 Z3028 121),(R (R (R Z7036 u64 64) u116 116) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4570 u106 106),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1410,(R (R (R Z5166 u45 45) u86 86) u109 109),Z1410,Z1410⟩,⟨Z2454,Z6002,Z2454,Z2454⟩,⟨Z3422,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z512,(R (R Z4748 u78 78) u79 79),Z512,Z512⟩,⟨Z1818,(R (R Z5355 u45 45) u109 109),Z1818,Z1818⟩,⟨Z2684,(R Z6442 u116 116),Z2684,Z2684⟩,⟨Z3729,(R (R Z7672 u64 64) u128 128),Z3729,Z3729⟩⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4881 u45 45) u78 78) u109 109),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2007,Z5526,Z2007,Z2007⟩,⟨Z2865,(R Z6790 u47 47),Z2865,Z2865⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4314 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1186,(R Z5044 u79 79),Z1186,Z1186⟩,⟨Z2237,(R Z5783 u106 106),Z2237,Z2237⟩,⟨(R Z3102 u116 116),(R (R Z7081 u64 64) u128 128),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u4 Z339 4),Z4609,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u30 Z1505 30),(R Z5198 u106 106),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R Z2501 u128 128),Z6110,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3498,(R Z7389 u47 47),Z3498,Z3498⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4776 u45 45) u78 78) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u68 Z1862 68),(R (R Z5392 u45 45) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2742 117),(R (R Z6532 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3792,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3792,Z3792⟩⟩,⟨⟨Z914,(R Z4902 u78 78),Z914,Z914⟩,⟨Z2029,(R Z5547 u106 106),Z2029,Z2029⟩,⟨(R u57 Z2921 57),(R Z6865 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4052 u79 79) u86 86)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4363 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1271 121),(R Z5074 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2266,(R (R Z5821 u45 45) u109 109),Z2266,Z2266⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7166 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4647 u45 45) u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z5250 u45 45) u109 109),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2581,(R Z6226 u116 116),Z2581,Z2581⟩,⟨Z3583,(R (R Z7478 u64 64) u128 128),Z3583,Z3583⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4823 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1948 u46 46),(R (R (R Z5423 u45 45) u91 91) u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2760 53),(R Z6678 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3833,(R (R (R (R Z7851 u46 46) u64 64) u116 116) u128 128),Z3833,Z3833⟩⟩,⟨⟨(R u4 Z973 4),(R Z4928 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2062,Z5571,Z2062,Z2062⟩,⟨(R u121 Z2944 121),Z6910,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4213 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1070 u86 86),(R Z4976 u79 79),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 Z2125 121),Z5706,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3000 57),(R (R Z6970 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4514 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1343,(R Z5114 u86 86),Z1343,Z1343⟩,⟨(R (R Z2398 u78 78) u109 109),Z5858,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3373,(R (R Z7237 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z459,(R (R Z4734 u78 78) u79 79),Z459,Z459⟩,⟨Z1773,(R (R (R Z5319 u45 45) u91 91) u109 109),Z1773,Z1773⟩,⟨Z2667,Z6350,Z2667,Z2667⟩,⟨Z3692,(R (R Z7577 u64 64) u128 128),Z3692,Z3692⟩⟩,⟨⟨(R (R Z729 u31 31) u47 47),(R (R Z4866 u78 78) u106 106),(R (R Z729 u31 31) u47 47),(R (R Z729 u31 31) u47 47)⟩,⟨Z1975,(R (R (R Z5485 u45 45) u91 91) u109 109),Z1975,Z1975⟩,⟨(R u53 Z2822 53),(R Z6745 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4282 u45 45) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1156,(R (R (R Z5021 u45 45) u79 79) u109 109),Z1156,Z1156⟩,⟨(R Z2214 u47 47),(R (R (R Z5762 u45 45) u106 106) u109 109),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3050 u91 91),(R Z7050 u47 47),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z281,(R Z4581 u106 106),Z281,Z281⟩,⟨(R Z1419 u32 32),(R (R (R Z5170 u45 45) u86 86) u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6026 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3428,(R Z7303 u46 46),Z3428,Z3428⟩⟩,⟨⟨Z523,(R (R (R Z4753 u78 78) u86 86) u91 91),Z523,Z523⟩,⟨(R u4 Z1828 4),(R (R Z5365 u45 45) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3760,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3760,Z3760⟩⟩,⟨⟨(R u1 Z819 1),(R Z4887 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z2011,Z5531,Z2011,Z2011⟩,⟨(R Z2881 u64 64),(R Z6803 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R (R Z4017 u45 45) u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4328 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1216 96),(R Z5049 u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2241,(R (R Z5790 u45 45) u109 109),Z2241,Z2241⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7116 u116 116),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4626 u45 45) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u30 Z1509 30),(R Z5216 u91 91),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R Z2505 u128 128),Z6142,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3538,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R u68 Z574 68),(R Z4792 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u53 Z1887 53),(R (R Z5396 u45 45) u109 109),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2747 117),Z6630,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3799,(R (R Z7826 u64 64) u128 128),Z3799,Z3799⟩⟩,⟨⟨Z922,(R (R Z4907 u79 79) u86 86),Z922,Z922⟩,⟨Z2038,(R (R Z5551 u45 45) u109 109),Z2038,Z2038⟩,⟨(R u121 Z2931 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4064 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4390 u45 45) u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1288,(R Z5081 u86 86),Z1288,Z1288⟩,⟨Z2274,(R (R Z5825 u45 45) u109 109),Z2274,Z2274⟩,⟨(R (R Z3237 u31 31) u47 47),(R (R (R Z7172 u64 64) u116 116) u128 128),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨Z387,Z4676,Z387,Z387⟩,⟨(R u65 Z1689 65),Z5266,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2606,Z6234,Z2606,Z2606⟩,⟨Z3593,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4839 u78 78) u106 106),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1954,(R Z5453 u91 91),Z1954,Z1954⟩,⟨(R u117 Z2780 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3840⟩,⟨⟨(R u4 Z984 4),(R (R Z4937 u79 79) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2068,Z5576,Z2068,Z2068⟩,⟨(R u57 Z2948 57),(R Z6914 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4134 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4244,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 Z1087 30),(R Z4998 u79 79),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2152,(R (R Z5726 u45 45) u109 109),Z2152,Z2152⟩,⟨(R u57 Z3010 57),(R Z7014 u116 116),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4547,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1355,(R Z5146 u86 86),Z1355,Z1355⟩,⟨Z2433,Z5866,Z2433,Z2433⟩,⟨Z3382,(R (R Z7271 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z466,(R (R Z4739 u78 78) u79 79),Z466,Z466⟩,⟨Z1790,(R Z5330 u106 106),Z1790,Z1790⟩,⟨Z2674,(R Z6386 u46 46),Z2674,Z2674⟩,⟨Z3710,(R (R Z7626 u64 64) u128 128),Z3710,Z3710⟩⟩,⟨⟨Z760,(R Z4872 u78 78),Z760,Z760⟩,⟨Z1984,(R Z5496 u91 91),Z1984,Z1984⟩,⟨(R u117 Z2836 117),(R Z6761 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4290,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u95 Z1163 95),(R (R (R Z5029 u45 45) u79 79) u109 109),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z2222,(R (R (R Z5767 u45 45) u106 106) u109 109),Z2222,Z2222⟩,⟨(R Z3074 u64 64),(R Z7065 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z304,(R (R Z4589 u45 45) u109 109),Z304,Z304⟩,⟨(R u96 Z1433 96),(R Z5176 u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2484,Z6038,Z2484,Z2484⟩,⟨Z3470,(R (R Z7331 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4759 u78 78) u86 86),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u4 Z1836 4),(R (R Z5382 u45 45) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),(R (R Z6491 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3776,(R (R Z7722 u64 64) u128 128),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z845 65),(R Z4893 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2018,Z5538,Z2018,Z2018⟩,⟨Z2901,Z6821,Z2901,Z2901⟩,(R Z4030 u78 78)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4345 u91 91),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R Z1231 u86 86),(R Z5056 u79 79),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2248,(R (R Z5795 u45 45) u109 109),Z2248,Z2248⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7149 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4634 u45 45) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u30 Z1519 30),Z5226,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6166 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3543,(R Z7421 u116 116),Z3543,Z3543⟩⟩,⟨⟨(R u68 Z583 68),(R Z4798 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u117 Z1909 117),Z5405,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2752 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3808,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3808,Z3808⟩⟩,⟨⟨Z940,(R (R Z4917 u79 79) u86 86),Z940,Z940⟩,⟨Z2047,(R (R Z5559 u45 45) u109 109),Z2047,Z2047⟩,⟨(R u121 Z2935 121),(R (R (R Z6883 u64 64) u116 116) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4074 u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4406,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u30 Z1300 30),(R (R Z5088 u86 86) u91 91),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2285,(R (R Z5829 u45 45) u109 109),Z2285,Z2285⟩,⟨Z3317,(R (R Z7187 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z396 1),Z4683,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1720,(R (R Z5277 u45 45) u109 109),Z1720,Z1720⟩,⟨Z2611,Z6270,Z2611,Z2611⟩,⟨Z3620,(R Z7510 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u30 Z655 30),(R Z4843 u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1962,(R Z5463 u91 91),Z1962,Z1962⟩,⟨(R u117 Z2785 117),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3860⟩,⟨⟨(R u68 Z999 68),(R Z4948 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2073,Z5586,Z2073,Z2073⟩,⟨(R u57 Z2952 57),(R Z6928 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4161 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4258,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 Z1096 30),(R Z5010 u79 79),(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R Z2161 u46 46),(R (R Z5730 u45 45) u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3014 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z248,(R (R (R Z4558 u45 45) u106 106) u109 109),Z248,Z248⟩,⟨Z1394,(R (R Z5155 u86 86) u106 106),Z1394,Z1394⟩,⟨(R (R Z2450 u79 79) u109 109),Z5966,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3413,(R (R Z7282 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R (R Z4743 u45 45) u78 78) u79 79) u109 109),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1814,Z5336,Z1814,Z1814⟩,⟨Z2679,(R (R Z6399 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3724,Z7635,Z3724,Z3724⟩⟩,⟨⟨Z780,(R (R (R Z4877 u45 45) u78 78) u109 109),Z780,Z780⟩,⟨(R Z2002 u47 47),(R Z5508 u91 91),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2846 117),(R Z6777 u116 116),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R (R Z3976 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4302,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u95 Z1172 95),(R (R (R Z5033 u45 45) u79 79) u109 109),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2232,(R Z5776 u106 106),Z2232,Z2232⟩,⟨Z3094,Z7074,Z3094,Z3094⟩⟩,⟨⟨(R Z332 u79 79),Z4599,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1447,(R Z5188 u86 86),Z1447,Z1447⟩,⟨Z2491,(R Z6094 u116 116),Z2491,Z2491⟩,⟨Z3486,(R (R Z7352 u64 64) u128 128),Z3486,Z3486⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4764 u78 78) u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u68 Z1851 68),Z5388,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2738 117),Z6514,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3784,(R (R (R Z7732 u64 64) u116 116) u128 128),Z3784,Z3784⟩⟩,⟨⟨Z885,(R Z4898 u78 78),Z885,Z885⟩,⟨Z2025,(R Z5542 u106 106),Z2025,Z2025⟩,⟨(R Z2909 u128 128),(R Z6835 u46 46),(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R Z4039 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4354 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u57 Z1248 57),(R (R (R Z5065 u45 45) u86 86) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2258,Z5815,Z2258,Z2258⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7159 u46 46),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4641 u45 45) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 (R u95 Z1583 95) 96),Z5231,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6206,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3575,(R Z7441 u47 47),Z3575,Z3575⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4811 u78 78) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1928,Z5410,Z1928,Z1928⟩,⟨(R u53 Z2756 53),(R Z6666 u116 116),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3827,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3827,Z3827⟩⟩,⟨⟨(R Z967 u91 91),(R Z4921 u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2055,(R (R Z5563 u45 45) u109 109),Z2055,Z2055⟩,⟨(R u121 Z2940 121),(R Z6898 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4105 u79 79)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4470,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1328,(R Z5104 u86 86),Z1328,Z1328⟩,⟨(R Z2291 u106 106),(R (R Z5833 u45 45) u109 109),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3339,(R Z7199 u47 47),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z421 65),Z4696,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1750,(R (R Z5287 u45 45) u109 109),Z1750,Z1750⟩,⟨Z2635,(R (R Z6289 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3647,(R (R Z7545 u64 64) u128 128),Z3647,Z3647⟩⟩,⟨⟨Z663,(R (R (R Z4851 u45 45) u78 78) u109 109),Z663,Z663⟩,⟨Z1966,(R (R (R Z5473 u45 45) u91 91) u109 109),Z1966,Z1966⟩,⟨(R u53 Z2808 53),(R (R (R Z6710 u64 64) u116 116) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3868⟩,⟨⟨(R u68 Z1010 68),(R (R (R (R Z4958 u45 45) u79 79) u91 91) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2079,(R (R Z5681 u45 45) u109 109),Z2079,Z2079⟩,⟨(R u57 Z2956 57),Z6940,(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4178 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24162 ok24162)
