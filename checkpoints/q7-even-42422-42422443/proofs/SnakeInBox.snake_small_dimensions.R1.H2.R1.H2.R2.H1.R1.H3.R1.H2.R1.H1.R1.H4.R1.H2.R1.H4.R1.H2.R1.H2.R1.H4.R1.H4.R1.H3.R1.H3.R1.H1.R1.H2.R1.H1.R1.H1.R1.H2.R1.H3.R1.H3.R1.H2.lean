import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s38354 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260743) (lf 108861181181966) (lf 90117)) (node (lf 15100813465) (lf 1026932874152804428) (lf 999913478834225208) (lf 15100813465)) (node (lf 15638143177) (lf 963872580610506796) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 1022431474555158548) (lf 1958125) (lf 1958125))) (node (node (lf 1646737) (lf 3506547) (lf 6125039690877872898070) (lf 1646737)) (node (lf 12550791339) (lf 1135033558995271782) (lf 12550791339) (lf 12550791339)) (node (lf 14430134419) (lf 1116988373153202222) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 1022425978204897318) (lf 2023669) (lf 2023669))) (node (node (lf 7674638256168252850316) (lf 138547391594524) (lf 120956614328346) (lf 7674638256168252850316)) (node (lf 93091568007182266614972436) (lf 1135009369000722460) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711885015) (lf 963872580610670650) (lf 16711885015) (lf 16711885015)) (node (lf 9187586568371679461560) (lf 2056414) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 86871821664394) (lf 1008901983103090734) (lf 120957285416996) (lf 86871821664394)) (node (lf 12685090977) (lf 1008893184392462366) (lf 12685090977) (lf 12685090977)) (node (lf 57731139018789) (lf 9298185951520720978006) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211543) (lf 972854491232059404) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3342673) (lf 990876590349172756) (lf 1335435)) (node (lf 55528894341157) (lf 126450682937349) (lf 118759872987196) (lf 55528894341157)) (node (lf 12249124496039062568972) (lf 136347495546924) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501029) (lf 124809334931478) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476787339) (lf 3506557) (lf 8560036930209727168534) (lf 11476787339)) (node (lf 90673421238059478307602444) (lf 86866653331484) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16443285653) (lf 9372080992216517935150) (lf 16443285653) (lf 16443285653)) (node (lf 2007157) (lf 16845766704) (lf 2007157) (lf 2007157))) (node (node (lf 83417800140907063963435012) (lf 1134993976576671774) (lf 91270202834976) (lf 83417800140907063963435012)) (node (lf 3825639449) (lf 139646433083420) (lf 3825639449) (lf 3825639449)) (node (lf 23220338762) (lf 9298167921729048674362) (lf 23220338762) (lf 23220338762)) (node (lf 1139548161054572732) (lf 6789068428839538032652) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10478020867438799962124) (lf 5234917381) (lf 7674674288259443916838) (lf 10478020867438799962124)) (node (lf 55530505150531) (lf 9150503881753393463326) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563847118798918) (lf 9372081021903331885156) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178785) (lf 7969660050658608447502) (lf 3178785) (lf 3178785)))) (node (node (node (lf 188423) (lf 3539291) (lf 96766955749396) (lf 188423)) (node (lf 1035920284480454790) (lf 1026938371845161046) (lf 15570108478) (lf 1035920284480454790)) (node (lf 130306960629901) (lf 1135032458745249836) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735119) (lf 1022408385615937568) (lf 8523735119) (lf 8523735119))) (node (node (lf 81604190059559036492267526) (lf 86870344319004) (lf 122055857520662) (lf 81604190059559036492267526)) (node (lf 131403384938639) (lf 126450682658844) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748167) (lf 117653516173364) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 1130522266342981692) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 8926117932) (lf 122056528609312) (lf 1253401)) (node (lf 103916399648923) (lf 1117019159478976540) (lf 103916399648923) (lf 103916399648923)) (node (lf 1144037465621446814) (lf 9150548943038434689100) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3227907) (lf 6493974566855176880140) (lf 3227907) (lf 3227907))) (node (node (lf 10551816850382935736334) (lf 138546787024901) (lf 14765309990) (lf 10551816850382935736334)) (node (lf 98530627489893313900199942) (lf 9150593953745941037086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 1022425976460066828) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178801) (lf 6493974567954688507918) (lf 3178801) (lf 3178801)))) (node (node (node (lf 598033) (lf 3506535) (lf 9932619796) (lf 598033)) (node (lf 12416524455) (lf 1135030260326170720) (lf 122060556337232) (lf 12416524455)) (node (lf 12396576851988690042896) (lf 7527109347266800336942) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 130857723297968) (lf 1022420480512458788) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 2214731789) (lf 5234720773) (lf 720660606935629850) (lf 2214731789)) (node (lf 1450129) (lf 112155286732828) (lf 1450129) (lf 1450129)) (node (lf 8191327264458147414166) (lf 1117018059967332404) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077785) (lf 1022435876628267088) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12416393365) (lf 139646903238700) (lf 747687702258040868) (lf 12416393365)) (node (lf 68723570810925) (lf 1144001175226777630) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890961617) (lf 1117010363385823310) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260685) (lf 990883186882166796) (lf 3260685) (lf 3260685))) (node (node (lf 999886538786652302) (lf 1026922978548154426) (lf 999913478297354288) (lf 999886538786652302)) (node (lf 7047028807) (lf 1035923578652311596) (lf 7047028807) (lf 7047028807)) (node (lf 15638241449) (lf 1022431474152505358) (lf 15638241449) (lf 15638241449)) (node (lf 3391803) (lf 7674638246268285353998) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286731) (lf 3440973) (lf 122060555796494) (lf 286731)) (node (lf 2617548835) (lf 1117004865827602437) (lf 122060556140600) (lf 2617548835)) (node (lf 630859) (lf 1116994970222805036) (lf 630859) (lf 630859)) (node (lf 1941675) (lf 15234924564) (lf 1941675) (lf 1941675))) (node (node (lf 7379454317793767374980) (lf 3408249) (lf 990879889018322966) (lf 7379454317793767374980)) (node (lf 837765199679471754) (lf 1135043453861691397) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832787653) (lf 8486466139891008454702) (lf 14832787653) (lf 14832787653)) (node (lf 2007219) (lf 1044959919260631078) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 139647037456412) (lf 108861986488346) (lf 1812127763)) (node (lf 4228325399) (lf 1008918473160097820) (lf 4228325399) (lf 4228325399)) (node (lf 123709622509721) (lf 1116994970222968890) (lf 123709622509721) (lf 123709622509721)) (node (lf 2089211) (lf 5903597691702104670220) (lf 2089211) (lf 2089211))) (node (node (lf 837756402512576650) (lf 1035923580867362862) (lf 107763145932836) (lf 837756402512576650)) (node (lf 12617973920) (lf 1134993975837884446) (lf 12617973920) (lf 12617973920)) (node (lf 130307766132933) (lf 9298276023513268551766) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162395) (lf 9395748876) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3490135) (lf 720657308400746516) (lf 1597603)) (node (lf 1026913085091496068) (lf 136348368306254) (lf 122058944577598) (lf 1026913085091496068)) (node (lf 121509793849541) (lf 1026938369496236076) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389500973) (lf 15234940950) (lf 8389500973) (lf 8389500973))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 999895884366217238) (lf 7453250302387237781643)) (node (lf 34637904994319) (lf 1035914782559158300) (lf 34637904994319) (lf 34637904994319)) (node (lf 1098997070428668052) (lf 1008908577555300404) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8389566565) (lf 1022425979412856888) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268876947) (lf 95666437472300) (lf 96767761055776) (lf 10268876947)) (node (lf 16711622825) (lf 1117010363385823260) (lf 16711622825) (lf 16711622825)) (node (lf 190221015138330) (lf 9371972912422530613306) (lf 190221015138330) (lf 190221015138330)) (node (lf 69826975227967) (lf 999880490532110348) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 18144022454295) (lf 117653515960325) (lf 990895283255083046) (lf 18144022454295)) (node (lf 11953940561512800755716) (lf 1008893184392675358) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407277777063) (lf 1022395190134030348) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309861) (lf 5903633721598635327502) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1237127) (lf 3490145) (lf 990893083023835156) (lf 1237127)) (node (lf 2751782949) (lf 1117010364392734806) (lf 7969930296323065118788) (lf 2751782949)) (node (lf 8707854109071898132620) (lf 1135043453861691436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2089199) (lf 1130506871300915232) (lf 2089199) (lf 2089199))) (node (node (lf 96217938927759) (lf 2953019399) (lf 990900779739562006) (lf 96217938927759)) (node (lf 1071953480082866318) (lf 95661001654300) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 122610110881943) (lf 136347495546932) (lf 122610110881943) (lf 122610110881943)) (node (lf 1040503) (lf 124809065988158) (lf 1040503) (lf 1040503))) (node (node (lf 5972893719) (lf 125351036813317) (lf 990900780410650656) (lf 5972893719)) (node (lf 1126003273486450842) (lf 1144050653250650140) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1843297) (lf 9371954907919625748556) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 7674566187574735667212) (lf 3514795) (lf 3514795))) (node (node (lf 88521357582479) (lf 139646903238708) (lf 8560118009296671146032) (lf 88521357582479)) (node (lf 118210990497987) (lf 9150611968144450551838) (lf 118210990497987) (lf 118210990497987)) (node (lf 108807751456828358694338600) (lf 1044959917515800588) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391797) (lf 990879888481452046) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79791760605869320014184452) (lf 3309929) (lf 107762072190996) (lf 79791760605869320014184452)) (node (lf 15637749925) (lf 1035953267547095140) (lf 14899937368) (lf 15637749925)) (node (lf 14027432081) (lf 8412553062806469427246) (lf 14027432081) (lf 14027432081)) (node (lf 129757943038128) (lf 1022425978070679588) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 5436088337) (lf 117656804573212) (lf 6125057707475405668378) (lf 5436088337)) (node (lf 483379) (lf 125351036878876) (lf 483379) (lf 483379)) (node (lf 9076798001593970114710) (lf 1144040757645852724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466033208) (lf 15235416144) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14564139161) (lf 95666437521454) (lf 792723698531827748) (lf 14564139161)) (node (lf 16912982202) (lf 783713201815928862) (lf 16912982202) (lf 16912982202)) (node (lf 1013431976714764496) (lf 1135030259721961550) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211535) (lf 96766418878476) (lf 3211535) (lf 3211535))) (node (node (lf 53328528793629) (lf 1116994971229945914) (lf 14765391920) (lf 53328528793629)) (node (lf 5973352521) (lf 102258474123308) (lf 5973352521) (lf 5973352521)) (node (lf 9150634525732254580904) (lf 16845488142) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522875) (lf 6936804512115580141582) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 5903633724897170210836) (lf 1138821)) (node (lf 11476983971) (lf 1144026463994478597) (lf 972880879511126076) (lf 11476983971)) (node (lf 112163810721930) (lf 963882476215304236) (lf 112163810721930) (lf 112163810721930)) (node (lf 1958059) (lf 1022407285433204758) (lf 1958059) (lf 1958059))) (node (node (lf 2885787659) (lf 3506553) (lf 6936714444521079078934) (lf 2885787659)) (node (lf 33538393350157) (lf 1144052852743716988) (lf 33538393350157) (lf 33538393350157)) (node (lf 16443482329) (lf 8486511175887282241582) (lf 16443482329) (lf 16443482329)) (node (lf 2023603) (lf 1130506872374657072) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 918821194462494750) (lf 14765211674) (lf 14161191059)) (node (lf 4228177943) (lf 1135019264605519900) (lf 4228177943) (lf 4228177943)) (node (lf 16711950553) (lf 8412679170193105797178) (lf 16711950553) (lf 16711950553)) (node (lf 1711436585663037500) (lf 7674485122781442850828) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 15944730714125) (lf 1135002772669693998) (lf 792724798043455526) (lf 15944730714125)) (node (lf 1597507) (lf 8264979101420431556638) (lf 1597507) (lf 1597507)) (node (lf 130307497435301) (lf 9371972933313251541088) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391773) (lf 999913475881435148) (lf 3391773) (lf 3391773)))) (node (node (node (lf 172037) (lf 3227993) (lf 6125057704176870785044) (lf 172037)) (node (lf 6912598055) (lf 138547525812302) (lf 122059749982270) (lf 6912598055)) (node (lf 130306155323589) (lf 1144031961552699436) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941709) (lf 1130506870898262042) (lf 1941709) (lf 1941709))) (node (node (lf 81000833945388945089052676) (lf 3539327) (lf 7674674279463350894614) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169870) (lf 95660598984732) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48934106587159) (lf 1135009369000722484) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712114405) (lf 12348842040) (lf 16712114405) (lf 16712114405))) (node (node (lf 84023517438318590189256710) (lf 9060122668) (lf 846764695037116448) (lf 84023517438318590189256710)) (node (lf 34638710399003) (lf 1035951066443415580) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980353229) (lf 9372062984415078187066) (lf 16980353229) (lf 16980353229)) (node (lf 210015244632126) (lf 82472767504396) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 34636831121431) (lf 125353386082356) (lf 120957419634726) (lf 34636831121431)) (node (lf 15369543875) (lf 1134993975838097438) (lf 15369543875) (lf 15369543875)) (node (lf 135805189808295) (lf 1022405085738827788) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375405) (lf 990874390923231246) (lf 3375405) (lf 3375405)))) (node (node (node (lf 335879) (lf 3424613) (lf 103364025614356) (lf 335879)) (node (lf 3288670245) (lf 1144031962022789206) (lf 14765555780) (lf 3288670245)) (node (lf 43435743043599) (lf 918829986595897390) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114718383) (lf 1022435873407041568) (lf 17114718383) (lf 17114718383))) (node (node (lf 783705509597364358) (lf 8925904924) (lf 999913476552523798) (lf 783705509597364358)) (node (lf 26941189365777) (lf 963865983540641820) (lf 26941189365777) (lf 26941189365777)) (node (lf 122609976631495) (lf 1117010363385823284) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114800375) (lf 1022425980218163268) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825475609) (lf 126452763508780) (lf 114359947362336) (lf 3825475609)) (node (lf 1548349) (lf 837756396002181150) (lf 1548349) (lf 1548349)) (node (lf 193520556703776) (lf 9371972922318135263308) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211529) (lf 6789140486433576091660) (lf 3211529) (lf 3211529))) (node (node (lf 122606218076311) (lf 918836587625283642) (lf 882802288551772208) (lf 122606218076311)) (node (lf 1035937878814244998) (lf 9298275992726942973982) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835916005) (lf 1022399588314824718) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408183) (lf 738668408375377934) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384583) (lf 3457387) (lf 122060555845652) (lf 1384583)) (node (lf 8560118009301034123428) (lf 1135032458745249797) (lf 15571075176) (lf 8560118009301034123428)) (node (lf 1728595) (lf 9371783754641110941742) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 1044959919126413348) (lf 958515) (lf 958515))) (node (node (lf 11879456911) (lf 125351036682245) (lf 990888685379911706) (lf 11879456911)) (node (lf 33538930286643) (lf 139646432870428) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526963769417) (lf 918836583800078394) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775325369) (lf 1044959922616074328) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2080612379) (lf 837765197262700590) (lf 828752495550857252) (lf 2080612379)) (node (lf 34638576082975) (lf 8486285987109820284958) (lf 34638576082975) (lf 34638576082975)) (node (lf 827491) (lf 1144040757645852750) (lf 827491) (lf 827491)) (node (lf 3326223) (lf 990893082486964236) (lf 3326223) (lf 3326223))) (node (node (lf 87046200935750735069642768) (lf 1144016568389681157) (lf 103366441533496) (lf 87046200935750735069642768)) (node (lf 14027399367) (lf 123151745187884) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 1022407285298987028) (lf 892971) (lf 892971)) (node (lf 3195205) (lf 990895281644470286) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 5903651739295679725588) (lf 1138823)) (node (lf 1351717) (lf 123154228576334) (lf 12616974396) (lf 1351717)) (node (lf 12249124497688531386436) (lf 1144026463994478636) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056363) (lf 1022420479572934678) (lf 2056363) (lf 2056363))) (node (node (lf 10403029131) (lf 3391869) (lf 6936723451720333836310) (lf 10403029131)) (node (lf 90673421238059478307651620) (lf 783713199668314140) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16443449493) (lf 9371972905825460846638) (lf 16443449493) (lf 16443449493)) (node (lf 1859795) (lf 1022435874480783408) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 1035914782559158277) (lf 738678303980027936) (lf 12013756563)) (node (lf 11437512784544570589206) (lf 125351037091868) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 136904298930377) (lf 9371909862027747311674) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104664395965) (lf 5682263784414951669772) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537319477269) (lf 102258474123269) (lf 96768163708966) (lf 33537319477269)) (node (lf 13624729795) (lf 9371783745845017919518) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 9372063005305799114848) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522845) (lf 122060555780108) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1220741) (lf 3391835) (lf 7231871355800711905300) (lf 1220741)) (node (lf 127005338443943) (lf 1008923973201428566) (lf 14899970110) (lf 127005338443943)) (node (lf 130306155323533) (lf 1135030259721961516) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 1022435873004388378) (lf 1957999) (lf 1957999))) (node (node (lf 112159649513604) (lf 9060335621) (lf 103364159832086) (lf 112159649513604)) (node (lf 97318524510351) (lf 5234851868) (lf 97318524510351) (lf 97318524510351)) (node (lf 12618104419557713788950) (lf 1026932871938015284) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007269) (lf 1022425979681292348) (lf 2007269) (lf 2007269))) (node (node (lf 7895918115861830975622) (lf 102263641554988) (lf 891800691847708704) (lf 7895918115861830975622)) (node (lf 11584834534455803985946) (lf 1035953265466703900) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 140202833862815) (lf 1135019264605536332) (lf 140202833862815) (lf 140202833862815)) (node (lf 140204511772894) (lf 693631312589963276) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 34636696870927) (lf 136347495333893) (lf 999907980068044838) (lf 34636696870927)) (node (lf 15369609413) (lf 9298122870339612098590) (lf 15369609413) (lf 15369609413)) (node (lf 9076843046387410583718) (lf 1022418279878557708) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408175) (lf 990876589946519566) (lf 3408175) (lf 3408175)))) (node (node (node (lf 335877) (lf 3359079) (lf 972858889278570516) (lf 335877)) (node (lf 7046832169) (lf 1035951068523839584) (lf 14765572166) (lf 7046832169)) (node (lf 1712209) (lf 1035923578652360750) (lf 1712209) (lf 1712209)) (node (lf 15906709681) (lf 10738229280) (lf 15906709681) (lf 15906709681))) (node (node (lf 1140973581) (lf 102263641554972) (lf 14765178902) (lf 1140973581)) (node (lf 11879702697) (lf 1116988373152940060) (lf 11879702697) (lf 11879702697)) (node (lf 122609976533143) (lf 1117015860944044084) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783959) (lf 124809469542470) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805780631) (lf 138546786959365) (lf 14899478560) (lf 10805780631)) (node (lf 33539064438813) (lf 1008893184392396830) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025212065) (lf 9372081008709192351820) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326217) (lf 990882087370522636) (lf 3326217) (lf 3326217))) (node (node (lf 8191075032088930599054) (lf 102263641718842) (lf 11811668016) (lf 8191075032088930599054)) (node (lf 1646665) (lf 837765192095219756) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 1022413881966198798) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522871) (lf 7969741115451901263886) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1384581) (lf 3482023) (lf 693636810148102166) (lf 1384581)) (node (lf 3959791659) (lf 1144039658604183652) (lf 3959791659) (lf 3959791659)) (node (lf 1761491) (lf 9150503890549486485550) (lf 1761491) (lf 1761491)) (node (lf 811091) (lf 1022418281623388198) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 126452897726492) (lf 990893083426488346) (lf 14026940557)) (node (lf 33538661720085) (lf 1008908577555300380) (lf 33538661720085) (lf 33538661720085)) (node (lf 103972048137830297584074776) (lf 8486421110491804434490) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136904835801273) (lf 1859804) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85231410240267290920763402) (lf 95666437734446) (lf 103365099356196) (lf 85231410240267290920763402)) (node (lf 8523341871) (lf 837756396002246686) (lf 8523341871) (lf 8523341871)) (node (lf 1859779) (lf 8486511197877514797142) (lf 1859779) (lf 1859779)) (node (lf 3277077) (lf 999902480764993548) (lf 3277077) (lf 3277077))) (node (node (lf 123705863954585) (lf 112159112151116) (lf 122058139222072) (lf 123705863954585)) (node (lf 14564270277) (lf 138546787024940) (lf 14564270277) (lf 14564270277)) (node (lf 811083) (lf 1022420479438716948) (lf 811083) (lf 811083)) (node (lf 3342661) (lf 1044913185855356942) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 114358739402766) (lf 90119)) (node (lf 15100813457) (lf 1035940071326973957) (lf 114361557975096) (lf 15100813457)) (node (lf 8560262142083443769540) (lf 1008908577555300396) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941731) (lf 1022435872601735188) (lf 1941731) (lf 1941731))) (node (node (lf 1384601) (lf 3539315) (lf 6789122477532624715798) (lf 1384601)) (node (lf 11745452171) (lf 1144040757645852677) (lf 11745452171) (lf 11745452171)) (node (lf 14832836819) (lf 1135002771931119662) (lf 14832836819) (lf 14832836819)) (node (lf 2056437) (lf 1022431475763118118) (lf 2056437) (lf 2056437))) (node (node (lf 1204243) (lf 138547525812252) (lf 122056125956122) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 1144016568389681180) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384921) (lf 1008908577555464250) (lf 14564384921) (lf 14564384921)) (node (lf 1121531562716496056) (lf 15571116136) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 102265185853586) (lf 1026916379263352837) (lf 122056797044772) (lf 102265185853586)) (node (lf 12685025441) (lf 1026907583170379806) (lf 12685025441) (lf 12685025441)) (node (lf 107598678076773038304280644) (lf 9371972927815693402198) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227927) (lf 120955674804236) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3359063) (lf 84672327663636) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 126452763508814) (lf 14765490236) (lf 88253503491431971867082756)) (node (lf 12249124497688531337228) (lf 138546787237932) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315693645) (lf 124809469149206) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624270987) (lf 3539325) (lf 91269531746326) (lf 13624270987)) (node (lf 1433647) (lf 963857187447488540) (lf 1433647) (lf 1433647)) (node (lf 1098999269854691524) (lf 918836583665713204) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8389599349) (lf 1022420481854636088) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182728842672787832836) (lf 1144001175697211422) (lf 792721499508572192) (lf 10182728842672787832836)) (node (lf 8120639541) (lf 1008923970718318620) (lf 8120639541) (lf 8120639541)) (node (lf 23220338714) (lf 9371954898024021098554) (lf 23220338714) (lf 23220338714)) (node (lf 1139548160517701820) (lf 6936642381429482881036) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10478020865789331144716) (lf 8926117940) (lf 8560118003799113007142) (lf 10478020865789331144716)) (node (lf 11953832472922519257092) (lf 9298077834343338311710) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798886) (lf 9298276032309361573990) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211553) (lf 990873291411587086) (lf 3211553) (lf 3211553)))) (node (node (node (lf 319495) (lf 3318163) (lf 6936804515414115024916) (lf 319495)) (node (lf 1035923583082487942) (lf 1035945568885194757) (lf 7969885260326791331908) (lf 1035923583082487942)) (node (lf 8707854109071898132676) (lf 1144039658134208556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 1022413883174158368) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370651179753903570950) (lf 86870478536732) (lf 10066837526) (lf 81605370651179753903570950)) (node (lf 792729753094504590) (lf 136347495268380) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 119311441748119) (lf 123151745400884) (lf 119311441748119) (lf 119311441748119)) (node (lf 991351) (lf 15235252284) (lf 991351) (lf 991351))) (node (node (lf 1677910037) (lf 9060335660) (lf 1044923081460006944) (lf 1677910037)) (node (lf 103916399583387) (lf 1135033558256893980) (lf 103916399583387) (lf 103916399583387)) (node (lf 139653010940062) (lf 9298122895628379537484) (lf 139653010940062) (lf 139653010940062)) (node (lf 3260675) (lf 6789122472035066576908) (lf 3260675) (lf 3260675))) (node (node (lf 88521357615255) (lf 138547391594548) (lf 14899527718) (lf 88521357615255)) (node (lf 98531217785703672605851654) (lf 9298167906335885885470) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 1022431474018287628) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244337) (lf 720654009865863182) (lf 3244337) (lf 3244337)))) (node (node (node (lf 335897) (lf 3539303) (lf 7305793440084505690132) (lf 335897)) (node (lf 15637749927) (lf 1135030260460388448) (lf 14765654096) (lf 15637749927)) (node (lf 12396644407632368042000) (lf 837765193437495342) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1071986469257216176) (lf 1130506871569350692) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 3288473613) (lf 8926117916) (lf 990879889286758426) (lf 3288473613)) (node (lf 1466419) (lf 5234917404) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1135032458745249844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66527500640313) (lf 124809335406672) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563877013) (lf 139646432804871) (lf 7305658340891777351716) (lf 14563877013)) (node (lf 68723570810909) (lf 783713200071098398) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890961569) (lf 1135024762163740750) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293453) (lf 91268860657676) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 1026922978682372154) (lf 114361021104176) (lf 1318945)) (node (lf 5436416069) (lf 1116988373152940076) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899593) (lf 124809334865934) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440955) (lf 990888684574605326) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548875) (lf 3457357) (lf 14765113358) (lf 548875)) (node (lf 11208532131) (lf 1117004866700378188) (lf 14765457464) (lf 11208532131)) (node (lf 647243) (lf 1135009369000722476) (lf 647243) (lf 647243)) (node (lf 1958115) (lf 16845537300) (lf 1958115) (lf 1958115))) (node (node (lf 1138699) (lf 3424633) (lf 999887088273063958) (lf 1138699)) (node (lf 26941055131661) (lf 1135043454465704056) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832787605) (lf 9150548926545760272430) (lf 14832787605) (lf 14832787605)) (node (lf 2056439) (lf 15235072038) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 86870478651422) (lf 114359544709146) (lf 10134659219)) (node (lf 3825524759) (lf 1026932871938015260) (lf 3825524759) (lf 3825524759)) (node (lf 136903762043081) (lf 1135009369000886330) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056379) (lf 6124958620587021942796) (lf 2056379) (lf 2056379))) (node (node (lf 18143888236565) (lf 1116988374160179246) (lf 14765293604) (lf 18143888236565)) (node (lf 12617908384) (lf 1144001175226843166) (lf 12617908384) (lf 12617908384)) (node (lf 130307766132901) (lf 9372062999808240975958) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195163) (lf 990899679556829196) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3539287) (lf 7969714097152671875092) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 138546787237893) (lf 972886377069330494) (lf 125355399856260)) (node (lf 112713566560397) (lf 1035945568885194796) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 16845553686) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 3441023) (lf 96767089967126) (lf 1155085)) (node (lf 34637770711055) (lf 1116979577059786780) (lf 34637770711055) (lf 34637770711055)) (node (lf 1098999269451923604) (lf 1026922976333217844) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389566517) (lf 1022431476971077688) (lf 8389566517) (lf 8389566517))) (node (node (lf 83572884127876) (lf 95666571690028) (lf 828750296527601696) (lf 83572884127876)) (node (lf 16711622809) (lf 1135024762163740700) (lf 16711622809) (lf 16711622809)) (node (lf 15101305037) (lf 9150620990736868098106) (lf 15101305037) (lf 15101305037)) (node (lf 210015244697710) (lf 81373255860236) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 18144022454287) (lf 125351036878853) (lf 103365233573926) (lf 18144022454287)) (node (lf 112713432342723) (lf 1026907583170592798) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805324288167) (lf 1022398488668962828) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227943) (lf 6124994650483552600078) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3514795) (lf 999900282278576148) (lf 1368199)) (node (lf 3288670247) (lf 1135024762163740677) (lf 999913479639531588) (lf 3288670247)) (node (lf 8707854107422429315212) (lf 1144050653250650156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958063) (lf 124805307678752) (lf 1958063) (lf 1958063))) (node (node (lf 96217938911371) (lf 9060057116) (lf 999907978994302998) (lf 96217938911371)) (node (lf 1071953480082833550) (lf 837765192095219740) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 135804250415303) (lf 138546787237940) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 16846127166) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797333) (lf 125353251864620) (lf 108862389141536) (lf 2214797333)) (node (lf 1126003273486385306) (lf 1144052852273938460) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 53332287299617) (lf 8486529206778466173004) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 990879888347234316) (lf 3547567) (lf 3547567))) (node (node (lf 122606352326807) (lf 139647037456436) (lf 101166881374256) (lf 122606352326807)) (node (lf 127008023060679) (lf 9298185920734395400222) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196222757367775272) (lf 15234859020) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3424565) (lf 999887087736193038) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1106053) (lf 3359083) (lf 108861583835156) (lf 1106053)) (node (lf 12416589993) (lf 1117018059967332357) (lf 127557845188696) (lf 12416589993)) (node (lf 15101206729) (lf 8486340039101441851438) (lf 15101206729) (lf 15101206729)) (node (lf 974965) (lf 1022431475628900388) (lf 974965) (lf 974965))) (node (node (lf 5436219409) (lf 123154228576284) (lf 90170288537626) (lf 5436219409)) (node (lf 12550824099) (lf 126450682724380) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 1135043453861691444) (lf 1777753) (lf 1777753)) (node (lf 13872496543862660726840) (lf 16846028880) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7969822190145161576596) (lf 95666571739182) (lf 990888686051000356) (lf 7969822190145161576596)) (node (lf 4228341807) (lf 7895990176750040891422) (lf 4228341807) (lf 4228341807)) (node (lf 1013431976714764448) (lf 1135032458745249870) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244303) (lf 6936804511016068513804) (lf 3244303) (lf 3244303))) (node (node (lf 53328528793625) (lf 1135009369000722437) (lf 14899609648) (lf 53328528793625)) (node (lf 7047094345) (lf 112155286732844) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 1022399588717477908) (lf 909421) (lf 909421)) (node (lf 3350935) (lf 828740400922951694) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 6789077440436839301140) (lf 1204357)) (node (lf 12013854883) (lf 1144026464464650316) (lf 120958896029756) (lf 12013854883)) (node (lf 1679437) (lf 1026932871938015276) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 1022408384944848918) (lf 1859787) (lf 1859787))) (node (node (lf 1812062219) (lf 3187075) (lf 738672806421889046) (lf 1812062219)) (node (lf 59926672416781) (lf 1144052852273938439) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832836757) (lf 9150593962542034059310) (lf 14832836757) (lf 14832836757)) (node (lf 2056419) (lf 124806381420592) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 86870478929950) (lf 14899429402) (lf 10403111059)) (node (lf 11437512784544570687526) (lf 1144026463994478620) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 15101272217) (lf 8486466146488078221370) (lf 15101272217) (lf 15101272217)) (node (lf 208915598835772) (lf 7969633027961332547596) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 33537051025429) (lf 1144009971319816197) (lf 990888686185218086) (lf 33537051025429)) (node (lf 4765294659) (lf 8486340030305348829214) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 9150621011627589025888) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440925) (lf 114358605185036) (lf 3440925) (lf 3440925)))) (node (node (node (lf 303109) (lf 3277145) (lf 738671706910261268) (lf 303109)) (node (lf 88859811084653856798556166) (lf 139646433083397) (lf 13959299134) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 1026943867054456876) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484325) (lf 1022425977399590938) (lf 16980484325) (lf 16980484325))) (node (node (lf 81000834017446539126980612) (lf 8925708295) (lf 999900282412793878) (lf 81000834017446539126980612)) (node (lf 91277957943850287122137102) (lf 3490021404) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48934106488855) (lf 1144016568389681204) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040053) (lf 15235219512) (lf 2040053) (lf 2040053))) (node (node (lf 118208171548823) (lf 102258474057733) (lf 990895282852429856) (lf 118208171548823)) (node (lf 34638576050203) (lf 1117015860944044060) (lf 34638576050203) (lf 34638576050203)) (node (lf 138553499295948) (lf 9372080998813587701818) (lf 138553499295948) (lf 138553499295948)) (node (lf 1720444884563640382) (lf 5903651734897633214476) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 34636831121423) (lf 126450682724357) (lf 122056931262502) (lf 34636831121423)) (node (lf 13758963909) (lf 1144001175227056158) (lf 13758963909) (lf 13758963909)) (node (lf 9076870068535266394310) (lf 1022407284762116108) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440941) (lf 999881590177972238) (lf 3440941) (lf 3440941)))) (node (node (node (lf 598023) (lf 3457381) (lf 882786895388983316) (lf 598023)) (node (lf 3825541157) (lf 1144031962157006934) (lf 990910678565584966) (lf 3825541157)) (node (lf 12322920481182758551622) (lf 95662746533934) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040927441) (lf 124809335013408) (lf 16040927441) (lf 16040927441))) (node (node (lf 783713206245908614) (lf 9060122652) (lf 114359276273686) (lf 783713206245908614)) (node (lf 11215841098488869093392) (lf 1008901980485435420) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976631447) (lf 1135024762163740724) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130791) (lf 15235317828) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972959257) (lf 126452897726508) (lf 118757993938976) (lf 5972959257)) (node (lf 33539064504365) (lf 918821190502809630) (lf 33539064504365) (lf 33539064504365)) (node (lf 1585320401054597152) (lf 9150621000632472748108) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227913) (lf 6936714439023520940044) (lf 3227913) (lf 3227913))) (node (node (lf 122606218076303) (lf 102259816349701) (lf 120958090723376) (lf 122606218076303)) (node (lf 8486466154191170060422) (lf 9372062969021915398174) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016103) (lf 1022401787338113038) (lf 16712016103) (lf 16712016103)) (node (lf 3424567) (lf 90169483231246) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646727) (lf 3506539) (lf 14765162516) (lf 1646727)) (node (lf 1400875) (lf 1135032459349426276) (lf 1400875) (lf 1400875)) (node (lf 712787) (lf 918829986730311726) (lf 712787) (lf 712787)) (node (lf 974947) (lf 15235055652) (lf 974947) (lf 974947))) (node (node (lf 14026940559) (lf 125353251864604) (lf 96767358402586) (lf 14026940559)) (node (lf 33538930286629) (lf 918836583665713180) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769369) (lf 7896125300132025040954) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905641238745) (lf 15235481688) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1946378251) (lf 918829990421299246) (lf 101166076067876) (lf 1946378251)) (node (lf 69823216705583) (lf 9150368773764572102686) (lf 69823216705583) (lf 69823216705583)) (node (lf 843875) (lf 1135043453861691470) (lf 843875) (lf 843875)) (node (lf 3178773) (lf 999900281741705228) (lf 3178773) (lf 3178773))) (node (node (lf 10625756950164884619280) (lf 1144016568860000314) (lf 882806686598283320) (lf 10625756950164884619280)) (node (lf 14564270279) (lf 125351036878892) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 1130493676355878932) (lf 909411) (lf 909411)) (node (lf 3227973) (lf 103363622961166) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 6789095454835348815892) (lf 1204359)) (node (lf 55528894275619) (lf 123154362794062) (lf 107764756545596) (lf 55528894275619)) (node (lf 12248998395249496195084) (lf 117653516173356) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1663147) (lf 1130506870629826582) (lf 1663147) (lf 1663147))) (node (node (lf 11476770955) (lf 3416479) (lf 747680005676646422) (lf 11476770955)) (node (lf 90673421184014633310388236) (lf 86864908501020) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16443482309) (lf 9298194936729743179822) (lf 16443482309) (lf 16443482309)) (node (lf 1859763) (lf 124809335144496) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 1035914784774340638) (lf 90170691190816) (lf 14161240211)) (node (lf 11437512784544167936022) (lf 126450682937372) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 136904298930329) (lf 8412724206189379584058) (lf 136904298930329) (lf 136904298930329)) (node (lf 139104127525053) (lf 5903624713299868942348) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537319477261) (lf 102263507337268) (lf 6936804525309719674918) (lf 33537319477261)) (node (lf 14161600707) (lf 918821190637289502) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 9372081019704308629600) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408159) (lf 14765096972) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1351813) (lf 3440987) (lf 91269397528596) (lf 1351813)) (node (lf 127005338427555) (lf 1008923973335646294) (lf 1802302) (lf 127005338427555)) (node (lf 130306960629957) (lf 1144037459110920236) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735143) (lf 124809469181978) (lf 8523735143) (lf 8523735143))) (node (node (lf 112159850864772) (lf 138547525812229) (lf 882787994900611094) (lf 112159850864772)) (node (lf 97318524477583) (lf 117653515894812) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419557713690646) (lf 1035940071326974004) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2023543) (lf 1022431477239513148) (lf 2023543) (lf 2023543))) (node (node (lf 963853893275631750) (lf 112159112134700) (lf 936836688792502304) (lf 963853893275631750)) (node (lf 11584825526706189451290) (lf 1117018059967332380) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 140202699579551) (lf 1144026463994495052) (lf 140202699579551) (lf 140202699579551)) (node (lf 140204511707358) (lf 990876589812301836) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 34636696838159) (lf 136348368306228) (lf 114360350015526) (lf 34636696838159)) (node (lf 8412634141899923931268) (lf 9371909846634584522782) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 1022420478901846028) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440943) (lf 999883789201260558) (lf 3440943) (lf 3440943)))) (node (node (node (lf 598021) (lf 3408231) (lf 120956211675156) (lf 598021)) (node (lf 7046897705) (lf 1035951068658057312) (lf 14899789894) (lf 7046897705)) (node (lf 53331750412365) (lf 1116988373152989230) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906513073) (lf 15235022880) (lf 15906513073) (lf 15906513073))) (node (node (lf 2214731791) (lf 112155286536197) (lf 14899396630) (lf 2214731791)) (node (lf 11879702673) (lf 1135002771930857500) (lf 11879702673) (lf 11879702673)) (node (lf 135804653068439) (lf 1135030259721961524) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 1044959921408114758) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393367) (lf 138547391594540) (lf 127554087092256) (lf 12416393367)) (node (lf 68723570860077) (lf 1026907583170314270) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025179345) (lf 1008923970718318670) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178765) (lf 999889286625263628) (lf 3178765) (lf 3178765))) (node (node (lf 999887088878043286) (lf 963872580610506757) (lf 107763951239216) (lf 999887088878043286)) (node (lf 4899528773) (lf 95662746484780) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915945) (lf 1022418280012775438) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277113) (lf 990883187016384526) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646725) (lf 3359091) (lf 990876590483390486) (lf 1646725)) (node (lf 3959808043) (lf 1144039658738401380) (lf 3959808043) (lf 3959808043)) (node (lf 1728707) (lf 9371864819434403758126) (lf 1728707) (lf 1728707)) (node (lf 811059) (lf 1022420480646676518) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 136347495137285) (lf 101165404979226) (lf 11879587985)) (node (lf 93089501971846011145191444) (lf 1026922976333217820) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12691900407449987383320) (lf 9150503897146556252218) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1121531563521933528) (lf 2056412) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 102815008776339) (lf 95666571952174) (lf 882795691482005540) (lf 102815008776339)) (node (lf 8523341855) (lf 918821190502875166) (lf 8523341855) (lf 8523341855)) (node (lf 1859747) (lf 9150593984532266614870) (lf 1859747) (lf 1859747)) (node (lf 3293461) (lf 103363488743436) (lf 3293461) (lf 3293461))) (node (node (lf 10805829777) (lf 112159246368844) (lf 1044936275599540280) (lf 10805829777)) (node (lf 15638012101) (lf 139646432870444) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 1130506870495608852) (lf 811051) (lf 811051)) (node (lf 3162439) (lf 9529966606) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548871) (lf 3375437) (lf 990910674807488526) (lf 548871)) (node (lf 1008894837821472912) (lf 1035940073407561804) (lf 999917876880801848) (lf 1008894837821472912)) (node (lf 1663051) (lf 1026922976333217836) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 124809469132820) (lf 2056429) (lf 2056429))) (node (node (lf 1646745) (lf 3252619) (lf 720658407912374294) (lf 1646745)) (node (lf 12550758563) (lf 1144040758115811430) (lf 12550758563) (lf 12550758563)) (node (lf 14564352197) (lf 1144009971320078382) (lf 14564352197) (lf 14564352197)) (node (lf 2007267) (lf 1022435873809694758) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 139646903238684) (lf 10335272986) (lf 1543675923)) (node (lf 3825623063) (lf 112155421147164) (lf 3825623063) (lf 3825623063)) (node (lf 123709622509769) (lf 1026922976333381690) (lf 123709622509769) (lf 123709622509769)) (node (lf 1121530463204868280) (lf 16846225512) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 102265185853578) (lf 1026916381478387758) (lf 1044925280483262500) (lf 102265185853578)) (node (lf 12416589985) (lf 1035914782559338526) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076773038304280612) (lf 9298194958719975735382) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277079) (lf 122055186432012) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3424599) (lf 6789122476433113088020) (lf 1335443)) (node (lf 92370051022980) (lf 126452897726542) (lf 14899707964) (lf 92370051022980)) (node (lf 121510062301387) (lf 139646433083436) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315693613) (lf 1044959918186889238) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476885643) (lf 3359103) (lf 6789194535126662774806) (lf 11476885643)) (node (lf 34637904994343) (lf 1008893184392282140) (lf 34637904994343) (lf 34637904994343)) (node (lf 990910679371776148) (lf 102259816349748) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8121131109) (lf 124806918291512) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182836929063844724740) (lf 1144001175831429150) (lf 7674638256163890004000) (lf 10182836929063844724740)) (node (lf 8120639529) (lf 1026938369496236060) (lf 8120639529) (lf 8120639529)) (node (lf 23220273178) (lf 8486529196882861523002) (lf 23220273178) (lf 23220273178)) (node (lf 9335178535360133824700) (lf 666609714825691148) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478020867438799912972) (lf 5234917383) (lf 101166210285606) (lf 10478020867438799912972)) (node (lf 97926681079912863791333380) (lf 9371864810638310735902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563297027211302) (lf 9372081023002843512934) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244321) (lf 81373390077966) (lf 3244321) (lf 3244321)))) (node (node (node (lf 581639) (lf 3375457) (lf 828743699457835028) (lf 581639)) (node (lf 1035923583015338118) (lf 1035945571099918422) (lf 999907982081310788) (lf 1035923583015338118)) (node (lf 8117504253868195217548) (lf 1117019159478976556) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449731119) (lf 1022418281220735008) (lf 7449731119) (lf 7449731119))) (node (node (lf 81605370723237347941498886) (lf 2953019397) (lf 107762206408726) (lf 81605370723237347941498886)) (node (lf 1071953480082866342) (lf 138546786959388) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 122610110881991) (lf 125351037091892) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800679) (lf 16845865020) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797335) (lf 117653515894789) (lf 10737926176) (lf 2214797335)) (node (lf 102816351084699) (lf 1144040757645852700) (lf 102816351084699) (lf 102816351084699)) (node (lf 1144037465621446814) (lf 9371909871923351961676) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3293443) (lf 6936696424625011425292) (lf 3293443) (lf 3293443))) (node (node (lf 88521357615247) (lf 138547525812276) (lf 828759092620623920) (lf 88521357615247)) (node (lf 98531217821732469624815622) (lf 9371954882630858309662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 1022435872064864268) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309873) (lf 7674566188674247294990) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598041) (lf 3178857) (lf 990899680093700116) (lf 598041)) (node (lf 11879653541) (lf 1144037459715145824) (lf 14899871824) (lf 11879653541)) (node (lf 14027432137) (lf 7896044228741662457902) (lf 14027432137) (lf 14027432137)) (node (lf 130857723101360) (lf 124805576114212) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 5435957261) (lf 9060335644) (lf 999887088541499418) (lf 5435957261)) (node (lf 434227) (lf 117653515960348) (lf 434227) (lf 434227)) (node (lf 9076770979996205891734) (lf 1117019159478976564) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466164312) (lf 124809469624400) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416458905) (lf 139647037456428) (lf 8560036937906308562980) (lf 12416458905)) (node (lf 68723570745373) (lf 6862972508620426952734) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890896033) (lf 1144031961552699470) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326221) (lf 792710504392294412) (lf 3326221) (lf 3326221))) (node (node (lf 18144022470681) (lf 1035930177802911802) (lf 118759067680816) (lf 18144022470681)) (node (lf 5973286981) (lf 1135002771930857516) (lf 5973286981) (lf 5973286981)) (node (lf 16712016073) (lf 1044959917650018318) (lf 16712016073) (lf 16712016073)) (node (lf 3473723) (lf 999895883829346318) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 14899331086) (lf 548883)) (node (lf 11476967587) (lf 1135019264605519877) (lf 14899675192) (lf 11476967587)) (node (lf 13758980291) (lf 1144016568389681196) (lf 13758980291) (lf 13758980291)) (node (lf 2056431) (lf 1022401787874983958) (lf 2056431) (lf 2056431))) (node (node (lf 1006739467) (lf 3449251) (lf 87970996813846) (lf 1006739467)) (node (lf 33538393350181) (lf 1144050653720461432) (lf 33538393350181) (lf 33538393350181)) (node (lf 14161584277) (lf 9298122879135705120814) (lf 14161584277) (lf 14161584277)) (node (lf 2023651) (lf 16845684774) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 783713205641134110) (lf 118757591285786) (lf 10403094675)) (node (lf 4228276263) (lf 1035940071326973980) (lf 4228276263) (lf 4228276263)) (node (lf 136903762043033) (lf 1144016568389845050) (lf 136903762043033) (lf 136903762043033)) (node (lf 2072701) (lf 6493893502061884063756) (lf 2072701) (lf 2072701))) (node (node (lf 18143888236557) (lf 1135002771930857477) (lf 14899511332) (lf 18143888236557)) (node (lf 12349472928) (lf 7527109338470707314718) (lf 12349472928) (lf 12349472928)) (node (lf 134705812644005) (lf 9372081014206750490710) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277083) (lf 107761535320076) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3178841) (lf 990879888884105236) (lf 1089541)) (node (lf 125355601207428) (lf 138547391594574) (lf 122059078811710) (lf 125355601207428)) (node (lf 121509793849485) (lf 1117010363385823276) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941733) (lf 1022405086678351898) (lf 1941733) (lf 1941733))) (node (node (lf 42334217805837) (lf 3473791) (lf 6936804516513626652694) (lf 42334217805837)) (node (lf 91276186993368266130636814) (lf 1134993975837704220) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1098999269854576788) (lf 1035930175722176564) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7852564533) (lf 1022435875017654328) (lf 7852564533) (lf 7852564533))) (node (node (lf 1237015) (lf 3490021381) (lf 7969822190140798730272) (lf 1237015)) (node (lf 136351858360472) (lf 1144031961552699420) (lf 136351858360472) (lf 136351858360472)) (node (lf 16980386013) (lf 9298194943326812946490) (lf 16980386013) (lf 16980386013)) (node (lf 1720444884563640382) (lf 6124994649384040972300) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 34636831121435) (lf 125353251864628) (lf 882796790993633318) (lf 34636831121435)) (node (lf 13490495683) (lf 1035914782559551518) (lf 13490495683) (lf 13490495683)) (node (lf 128108608413863) (lf 1022399588180606988) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309863) (lf 675618013592076302) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1630343) (lf 3375461) (lf 101165002326036) (lf 1630343)) (node (lf 3825541159) (lf 1135024762768031830) (lf 8560226106682844512324) (lf 3825541159)) (node (lf 8707854109071898083468) (lf 1144052852273938476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 1022425977802244128) (lf 17114718439) (lf 17114718439))) (node (node (lf 6420178585566483398790) (lf 95666437472284) (lf 108861718052886) (lf 6420178585566483398790)) (node (lf 1071952929991475342) (lf 918829986595848220) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441649815) (lf 139646433083444) (lf 119311441649815) (lf 119311441649815)) (node (lf 974951) (lf 15235530814) (lf 974951) (lf 974951))) (node (node (lf 3825410069) (lf 125351036813319) (lf 990906277968871456) (lf 3825410069)) (node (lf 9224218816401005428890) (lf 783713199668428830) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 193520556769360) (lf 9150611993433217990732) (lf 193520556769360) (lf 193520556769360)) (node (lf 3383707) (lf 87970325725196) (lf 3383707) (lf 3383707))) (node (node (lf 122606352326799) (lf 918836583665713157) (lf 999902483180912688) (lf 122606352326799)) (node (lf 127008023044291) (lf 9371972897029367824414) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282196222757233557544) (lf 16845471756) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3473717) (lf 87970459942926) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1187975) (lf 3391851) (lf 999913476418306068) (lf 1187975)) (node (lf 15637815465) (lf 1117018060839911524) (lf 1818844) (lf 15637815465)) (node (lf 15101206673) (lf 9150422825756193669166) (lf 15101206673) (lf 15101206673)) (node (lf 958563) (lf 1022435873675477028) (lf 958563) (lf 958563))) (node (node (lf 9731956877) (lf 123151744991239) (lf 747682204699901978) (lf 9731956877)) (node (lf 12550824083) (lf 136347495333916) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348809) (lf 1144050653250650164) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775456473) (lf 124809335472216) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1269787) (lf 837765192095219717) (lf 96768029491236) (lf 1269787)) (node (lf 4228341791) (lf 8264925058224903012382) (lf 4228341791) (lf 4228341791)) (node (lf 1013431976446263456) (lf 1144039658134208590) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260687) (lf 828739301411323916) (lf 3260687) (lf 3260687))) (node (node (lf 53328528777233) (lf 1135009369605242938) (lf 127555160834096) (lf 53328528777233)) (node (lf 7047159881) (lf 5234917420) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 1022401787740766228) (lf 893027) (lf 893027)) (node (lf 3547567) (lf 999900281875922958) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 7969669061156398088212) (lf 1335429)) (node (lf 12013887651) (lf 117656670355534) (lf 122058407657532) (lf 12013887651)) (node (lf 42336231399437) (lf 1035940071326973996) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859755) (lf 1022413882503069718) (lf 1859755) (lf 1859755))) (node (node (lf 2885804043) (lf 3219847) (lf 999889287296352278) (lf 2885804043)) (node (lf 33538124849165) (lf 1144052852877934716) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443449541) (lf 9298167915131978907694) (lf 16443449541) (lf 16443449541)) (node (lf 2056403) (lf 1022425978875985968) (lf 2056403) (lf 2056403))) (node (node (lf 12013723795) (lf 963857190736281630) (lf 6125057710773940551712) (lf 12013723795)) (node (lf 11437512784544570687510) (lf 117653516173340) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 16711885001) (lf 9150548933142830039098) (lf 16711885001) (lf 16711885001)) (node (lf 208915598770236) (lf 990869992742436876) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 33537051025421) (lf 1144009971790233646) (lf 999895885439959078) (lf 33537051025421)) (node (lf 13356277955) (lf 9150422816960100646942) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 9298194964217533874272) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473693) (lf 999917873928011788) (lf 3473693) (lf 3473693)))) (node (node (node (lf 565253) (lf 3342681) (lf 90169885884436) (lf 565253)) (node (lf 96218610196643) (lf 139646903238734) (lf 122060286918718) (lf 96218610196643)) (node (lf 130306960662733) (lf 1035951066443415596) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906676941) (lf 1022431474957811738) (lf 15906676941) (lf 15906676941))) (node (node (lf 79174300680324) (lf 9060057093) (lf 101165136543766) (lf 79174300680324)) (node (lf 91277957943849737030778894) (lf 102258474057756) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 47834326425623) (lf 112155421147188) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549861) (lf 16845832248) (lf 16980549861) (lf 16980549861))) (node (node (lf 118208171532435) (lf 102263507337260) (lf 103364830920736) (lf 118208171532435)) (node (lf 11584834534455804051498) (lf 1135030259721961500) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 140202833862871) (lf 963882476215320652) (lf 140202833862871) (lf 140202833862871)) (node (lf 1148555360443678942) (lf 6789095450437302304780) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 17044242358287) (lf 126452763508788) (lf 1044926379994890278) (lf 17044242358287)) (node (lf 125907840344261) (lf 8265105202209998159902) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 1022408384273760268) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457325) (lf 82472901722126) (lf 3457325) (lf 3457325)))) (node (node (node (lf 139269) (lf 3506533) (lf 891794094777942036) (lf 139269)) (node (lf 7046766629) (lf 1026943869269082208) (lf 8560262136579375169606) (lf 7046766629)) (node (lf 12322920481182758551566) (lf 963865983540690990) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040927409) (lf 124809469231136) (lf 16040927409) (lf 16040927409))) (node (node (lf 783713206178758790) (lf 102258473926661) (lf 118757322850326) (lf 783713206178758790)) (node (lf 1369121227842846736) (lf 1026916379263352860) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 118211661586583) (lf 1144031961552699444) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 16845930564) (lf 16712130775) (lf 16712130775))) (node (node (lf 5973155865) (lf 136347495268357) (lf 122060555943968) (lf 5973155865)) (node (lf 33539064504349) (lf 86866653446174) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025212121) (lf 9371981929517390020684) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260681) (lf 738667308863750156) (lf 3260681) (lf 3260681))) (node (node (lf 122606218043535) (lf 102263507501114) (lf 122057602351152) (lf 122606218043535)) (node (lf 1035945575462789254) (lf 9372080983420424912926) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638257865) (lf 1022405085873045518) (lf 15638257865) (lf 15638257865)) (node (lf 3473719) (lf 747675607630135310) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1187973) (lf 3539307) (lf 14899380244) (lf 1187973)) (node (lf 3154485291) (lf 1135032459483644004) (lf 3154485291) (lf 3154485291)) (node (lf 680003) (lf 7896125293534955274286) (lf 680003) (lf 680003)) (node (lf 974931) (lf 16845668388) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 125353386082332) (lf 6936804518712649908250) (lf 10805715085)) (node (lf 33538930286613) (lf 102259816349724) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691792317210438467608) (lf 8265060181606887161914) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136905641238713) (lf 16846094424) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3959660571) (lf 918829990555516974) (lf 846766894060372004) (lf 3959660571)) (node (lf 69823216705567) (lf 9297942726354516951070) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876195) (lf 1144050653250650190) (lf 1876195) (lf 1876195)) (node (lf 3195157) (lf 101164465455116) (lf 3195157) (lf 3195157))) (node (node (lf 10625756950164750401552) (lf 1144016568994218042) (lf 891813885987242040) (lf 10625756950164750401552)) (node (lf 15638012103) (lf 126450682724396) (lf 15638012103) (lf 15638012103)) (node (lf 909387) (lf 1022408384810631188) (lf 909387) (lf 909387)) (node (lf 3260741) (lf 120955809021966) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 6936669407425293664276) (lf 1335431)) (node (lf 55528357437477) (lf 125351037091845) (lf 108864268189756) (lf 55528357437477)) (node (lf 100344827885064449117683724) (lf 123151745400876) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224444023323630321834) (lf 1022425977131155478) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624254603) (lf 3441021) (lf 7674593214670058078230) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 837756396002066460) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14832672917) (lf 9298276001523035996206) (lf 14832672917) (lf 14832672917)) (node (lf 1728691) (lf 124809469362224) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 1116979577059786757) (lf 6494001599448057430048) (lf 7748434236364146507923)) (node (lf 1515577) (lf 136347495546908) (lf 1515577) (lf 1515577)) (node (lf 9150593986187843141784) (lf 8486511182484352008250) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1139548161054703836) (lf 6051198665889813790732) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 33537050976269) (lf 112155286732805) (lf 828753595062485030) (lf 33537050976269)) (node (lf 8338874188302428700867) (lf 7896125284738862252062) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 9298194966416557129828) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 14899314700) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1613957) (lf 3473755) (lf 792714902438805524) (lf 1613957)) (node (lf 783718705347707014) (lf 1026938369496236037) (lf 127558247841854) (lf 783718705347707014)) (node (lf 121509793800333) (lf 1035953265466703916) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927759) (lf 15234973722) (lf 7449927759) (lf 7449927759))) (node (node (lf 1171471) (lf 138547391594503) (lf 936831191234363414) (lf 1171471)) (node (lf 131403519221927) (lf 123151745122332) (lf 131403519221927) (lf 131403519221927)) (node (lf 12618104419007622332438) (lf 1117004865827602484) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523817079) (lf 1130517868296405052) (lf 8523817079) (lf 8523817079))) (node (node (lf 963857191877664902) (lf 112159246352428) (lf 972865486348337184) (lf 963857191877664902)) (node (lf 11584834533905444192282) (lf 1135032458745249820) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 139653010940118) (lf 8265105227498765598796) (lf 139653010940118) (lf 139653010940118)) (node (lf 1148555360443678942) (lf 999883789067042828) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10551816850933027127310) (lf 136347495333895) (lf 118758396592166) (lf 10551816850933027127310)) (node (lf 1630279) (lf 8412724190796216795166) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1130506869958737932) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 84671925010446) (lf 3457327) (lf 3457327)))) (node (node (node (lf 204817) (lf 3424615) (lf 122055723302932) (lf 204817)) (node (lf 11342766245) (lf 1117015861816655968) (lf 127556637229126) (lf 11342766245)) (node (lf 53331750412361) (lf 1135002771930906670) (lf 53331750412361) (lf 53331750412361)) (node (lf 15638077617) (lf 1022408385884373028) (lf 15638077617) (lf 15638077617))) (node (node (lf 3288473615) (lf 112159112134684) (lf 6789122479731647971354) (lf 3288473615)) (node (lf 1450159) (lf 1144009971319816220) (lf 1450159) (lf 1450159)) (node (lf 135804116066455) (lf 1144037459110920244) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050661371723990) (lf 15235334214) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14563877015) (lf 138547525812268) (lf 6789149506826970382372) (lf 14563877015)) (node (lf 68723570860061) (lf 1116979577059901470) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025179297) (lf 1026938369496236110) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195149) (lf 90169349013516) (lf 3195149) (lf 3195149))) (node (node (lf 999887088878043278) (lf 963872583899070522) (lf 999907980739133488) (lf 999887088878043278)) (node (lf 5436416071) (lf 963865983540641836) (lf 5436416071) (lf 5436416071)) (node (lf 16712016101) (lf 1022420479036063758) (lf 16712016101) (lf 16712016101)) (node (lf 3309881) (lf 999890386271125518) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1253521) (lf 3391859) (lf 999883789738131478) (lf 1253521)) (node (lf 90067113590792198824411146) (lf 1135033558256893957) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728659) (lf 963865983540903982) (lf 1728659) (lf 1728659)) (node (lf 679987) (lf 124805710331942) (lf 679987) (lf 679987))) (node (node (lf 14027071633) (lf 136348368306204) (lf 846761396502233114) (lf 14027071633)) (node (lf 93091568025198314593337380) (lf 1035930175722176540) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272279) (lf 9298077849736501100602) (lf 15101272279) (lf 15101272279)) (node (lf 1121531563521933496) (lf 127558584352872) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 102815008776331) (lf 963865983540641797) (lf 891802890870964260) (lf 102815008776331)) (node (lf 69823216607263) (lf 86866653511710) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876069) (lf 9298167937122211463254) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 882782497342472204) (lf 3326229) (lf 3326229))) (node (node (lf 123705863954577) (lf 963882479369502796) (lf 12348538936) (lf 123705863954577)) (node (lf 14564335817) (lf 918836583665713196) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 124804502372372) (lf 614443) (lf 614443)) (node (lf 3211591) (lf 999906878945787918) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155659) (lf 3391821) (lf 118756785979406) (lf 155659)) (node (lf 1335331) (lf 1035940073541779532) (lf 118759604551736) (lf 1335331)) (node (lf 5302231115) (lf 1035930175722176556) (lf 5302231115) (lf 5302231115)) (node (lf 1941707) (lf 1044959918052671508) (lf 1941707) (lf 1941707))) (node (node (lf 1646761) (lf 3375481) (lf 7969714098252183502870) (lf 1646761)) (node (lf 12550758539) (lf 1144040758250029158) (lf 12550758539) (lf 12550758539)) (node (lf 14564352149) (lf 8265105211006091182126) (lf 14564352149) (lf 14564352149)) (node (lf 2007251) (lf 124809469280294) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 139646432673799) (lf 990899680496353306) (lf 1812111379)) (node (lf 4228325415) (lf 963882476215304220) (lf 4228325415) (lf 4228325415)) (node (lf 136904298930391) (lf 1035930175722340410) (lf 136904298930391) (lf 136904298930391)) (node (lf 2072827) (lf 5460875833932270125068) (lf 2072827) (lf 2072827))) (node (node (lf 102264984453258) (lf 1035923578652311557) (lf 11006361636) (lf 102264984453258)) (node (lf 12617973936) (lf 1116979577059967006) (lf 12617973936) (lf 12617973936)) (node (lf 107598678076771388835266596) (lf 9371981935014948159574) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326231) (lf 1044912086343729164) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3473751) (lf 6936696429023057936404) (lf 1597587)) (node (lf 1026913085091496068) (lf 136347495546885) (lf 127555966140476) (lf 1026913085091496068)) (node (lf 114912724082829) (lf 1008923970718318636) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501005) (lf 10067140630) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624369291) (lf 3383707) (lf 990888685111476246) (lf 13624369291)) (node (lf 26941189316623) (lf 1026907583170199580) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098999269854691476) (lf 963872580610506804) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8121131061) (lf 1022424879901212728) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182836931263069331460) (lf 95660598984709) (lf 990888685782564896) (lf 10182836931263069331460)) (node (lf 11511308765289616048152) (lf 1035945568885194780) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 190221015138330) (lf 9298185936127558189114) (lf 190221015138330) (lf 190221015138330)) (node (lf 2089087) (lf 990873291277369356) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 9060335668) (lf 846767993571999782) (lf 1302559)) (node (lf 11953940559313576148996) (lf 963857187447881758) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777095) (lf 9372081032898448162936) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277089) (lf 5682272792713718054926) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1171591) (lf 3408225) (lf 7969822183543728963604) (lf 1171591)) (node (lf 1384489) (lf 1117010363385823237) (lf 108864805060676) (lf 1384489)) (node (lf 8707800064226900869260) (lf 1144040757645852716) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958119) (lf 1022420480244023328) (lf 1958119) (lf 1958119))) (node (node (lf 87420906365067) (lf 8925839388) (lf 7969885235038023893014) (lf 87420906365067)) (node (lf 8781442908838841073806) (lf 139646432804892) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804653084887) (lf 126450682937396) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800663) (lf 124807857881150) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410071) (lf 123154362794028) (lf 107762877497376) (lf 3825410071)) (node (lf 1126003273486450858) (lf 1135043453861691420) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139652943757470) (lf 9150593979034708475980) (lf 139652943757470) (lf 139652943757470)) (node (lf 3416479) (lf 720652910354235404) (lf 3416479) (lf 3416479))) (node (node (lf 122606352326811) (lf 139646432870405) (lf 999900284157624368) (lf 122606352326811)) (node (lf 98531217821735768226848774) (lf 8486529181489698734110) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738601) (lf 124809469067276) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375413) (lf 7969714093854136991758) (lf 3375413) (lf 3375413)))) (node (node (node (lf 598057) (lf 3260777) (lf 8560172037099036901396) (lf 598057)) (node (lf 12416524453) (lf 1035953265466703877) (lf 14765719640) (lf 12416524453)) (node (lf 15101206733) (lf 8264979110216524578862) (lf 15101206733) (lf 15101206733)) (node (lf 130857454665904) (lf 1022424878559035428) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 3288604689) (lf 117656670355484) (lf 87971265249306) (lf 3288604689)) (node (lf 3959857203) (lf 123151745187868) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061472918) (lf 1135033558256894004) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466164280) (lf 1044959922079203408) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563942553) (lf 95661001654277) (lf 91270471270436) (lf 14563942553)) (node (lf 16980091067) (lf 7527055295275178770462) (lf 16980091067) (lf 16980091067)) (node (lf 123709622460577) (lf 1117015860944044110) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162383) (lf 990888684440387596) (lf 3162383) (lf 3162383))) (node (node (lf 18144022470673) (lf 1035930177937129530) (lf 122060556075056) (lf 18144022470673)) (node (lf 7047028805) (lf 1144009971319816236) (lf 7047028805) (lf 7047028805)) (node (lf 16712016041) (lf 15234875406) (lf 16712016041) (lf 16712016041)) (node (lf 3506491) (lf 96766553096206) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 127552879132686) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1135019265209892940) (lf 936852081955291196) (lf 12013838499)) (node (lf 13758980235) (lf 112155421147180) (lf 13758980235) (lf 13758980235)) (node (lf 1958091) (lf 1022405086409916438) (lf 1958091) (lf 1958091))) (node (node (lf 1812045835) (lf 3473785) (lf 6125057705276382412822) (lf 1812045835)) (node (lf 26941055082509) (lf 1144052852273938437) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832836805) (lf 9371909855430677545006) (lf 14832836805) (lf 14832836805)) (node (lf 2023635) (lf 1022420481317765168) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 837756401169678366) (lf 122060555894810) (lf 12013707411)) (node (lf 4228276247) (lf 1117004865827602460) (lf 4228276247) (lf 4228276247)) (node (lf 15101272265) (lf 8265105217603160948794) (lf 15101272265) (lf 15101272265)) (node (lf 208915598835820) (lf 639588117061419020) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 33537319477275) (lf 1135002772535476270) (lf 6789194543922755797030) (lf 33537319477275)) (node (lf 103366442483872) (lf 837756397344473118) (lf 103366442483872) (lf 103366442483872)) (node (lf 128108474179749) (lf 9150612004428334268512) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375389) (lf 108861046964236) (lf 3375389) (lf 3375389)))) (node (node (node (lf 106501) (lf 3211609) (lf 87970862596116) (lf 106501)) (node (lf 1368103) (lf 138546787237895) (lf 13288128574) (lf 1368103)) (node (lf 121510062301381) (lf 1135024762163740716) (lf 121510062301381) (lf 121510062301381)) (node (lf 2072813) (lf 1022420479841370138) (lf 2072813) (lf 2072813))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 828744798969462806) (lf 80999653353768227677749252)) (node (lf 91277957943850287122169894) (lf 1144001175226662940) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761367) (lf 1116994970222805044) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 1044959920468590648) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838725143) (lf 8925904940) (lf 101165807632416) (lf 5838725143)) (node (lf 1531963) (lf 1026943867054456860) (lf 1531963) (lf 1531963)) (node (lf 139103322218701) (lf 9371981919621785370682) (lf 139103322218701) (lf 139103322218701)) (node (lf 210015244697662) (lf 675616914080448524) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 18144022421519) (lf 125351036878855) (lf 936839987327385638) (lf 18144022421519)) (node (lf 13758931139) (lf 1116979577060179998) (lf 13758931139) (lf 13758931139)) (node (lf 131407143297191) (lf 1022401787203895308) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309867) (lf 7305586271203111387150) (lf 3309867) (lf 3309867)))) (node (node (node (lf 204807) (lf 3391845) (lf 990895282047123476) (lf 204807)) (node (lf 7046766631) (lf 1135024762902249558) (lf 8560262135479863541828) (lf 7046766631)) (node (lf 44535523106831) (lf 837765192095268910) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 1022431475360464928) (lf 16040911023) (lf 16040911023))) (node (node (lf 711647915559436422) (lf 95666571690012) (lf 990906277297782806) (lf 711647915559436422)) (node (lf 1450033) (lf 95662746484764) (lf 1450033) (lf 1450033)) (node (lf 135804250415255) (lf 1035945568885194804) (lf 135804250415255) (lf 135804250415255)) (node (lf 974935) (lf 1859646) (lf 974935) (lf 974935))) (node (node (lf 5972893717) (lf 126450682658821) (lf 999913477223612448) (lf 5972893717)) (node (lf 1126002723126591642) (lf 86864908615710) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 193520556769312) (lf 9298185946023162839116) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178761) (lf 6125057699778824273932) (lf 3178761) (lf 3178761))) (node (node (lf 87421577519247) (lf 918836587491065914) (lf 103365904662576) (lf 87421577519247)) (node (lf 963880284776317062) (lf 9298194927933650157598) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257893) (lf 675618016075104270) (lf 15638257893) (lf 15638257893)) (node (lf 3522869) (lf 6125057700878335901710) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1253511) (lf 3441003) (lf 114359142055956) (lf 1253511)) (node (lf 15637881001) (lf 1117018059967332359) (lf 15571058792) (lf 15637881001)) (node (lf 1008921229187940496) (lf 9297996778346138517550) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958547) (lf 124809469263908) (lf 958547) (lf 958547))) (node (node (lf 10805715087) (lf 123154362794012) (lf 91269800181786) (lf 10805715087)) (node (lf 102266595197074) (lf 138546787024924) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526963769431) (lf 1144052852273938484) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456441) (lf 124809469689944) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 32437673631771) (lf 837765197128482862) (lf 6936804524210208047140) (lf 32437673631771)) (node (lf 8523341883) (lf 8412499010814847860766) (lf 8523341883) (lf 8523341883)) (node (lf 1013430876934635680) (lf 1135033558256894030) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293455) (lf 7969822179145682452492) (lf 3293455) (lf 3293455))) (node (node (lf 10625473221738958618640) (lf 1135009369739460666) (lf 846777889176649784) (lf 10625473221738958618640)) (node (lf 13490512069) (lf 117653515960364) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 1022405086275698708) (lf 893003) (lf 893003)) (node (lf 3178821) (lf 101164599672846) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 82473304375316) (lf 1597573)) (node (lf 8338730055520019054755) (lf 117656804573262) (lf 1044938474622795836) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 1117004865827602476) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056395) (lf 1022418280549646358) (lf 2056395) (lf 2056395))) (node (node (lf 9597722763) (lf 3375485) (lf 90170020102166) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 86864371630108) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564237461) (lf 9371954891426951331886) (lf 14564237461) (lf 14564237461)) (node (lf 2056371) (lf 1022431476434206768) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 1026907583170199557) (lf 6493992592248802672672) (lf 14161207443)) (node (lf 11437512781245633052694) (lf 123151745400860) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 16711884953) (lf 9298122885732774887482) (lf 16711884953) (lf 16711884953)) (node (lf 1711436585663037500) (lf 78074720927756) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 18143888187405) (lf 1144009971924451374) (lf 8560081975002093977638) (lf 18143888187405)) (node (lf 13624713411) (lf 9297996769550045495326) (lf 13624713411) (lf 13624713411)) (node (lf 8707908163813707907236) (lf 9298276029010826690656) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3490077) (lf 118756651761676) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1155205) (lf 3359067) (lf 747678906165018644) (lf 1155205)) (node (lf 127004935774371) (lf 139647037456462) (lf 14496235582) (lf 127004935774371)) (node (lf 121510062301325) (lf 1117015860944044076) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484301) (lf 972862188551864346) (lf 16980484301) (lf 16980484301))) (node (node (lf 918813498284261508) (lf 9060122629) (lf 846759197478977558) (lf 918813498284261508)) (node (lf 97318524510375) (lf 112155286667292) (lf 97318524510375) (lf 97318524510375)) (node (lf 12618104419557713788998) (lf 963882476215304244) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072821) (lf 1022424880169648188) (lf 2072821) (lf 2072821))) (node (node (lf 711652314142883974) (lf 102258474057735) (lf 882793492458749984) (lf 711652314142883974)) (node (lf 11584834534455804051482) (lf 1144037459110920220) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123710025162911) (lf 1117004865827618892) (lf 123710025162911) (lf 123710025162911)) (node (lf 140204511772910) (lf 6936669403027247153164) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 34636696870935) (lf 126452897726516) (lf 11140579366) (lf 34636696870935)) (node (lf 15369576645) (lf 9150548917749667250206) (lf 15369576645) (lf 15369576645)) (node (lf 8781695141208057757862) (lf 1022413881831981068) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506477) (lf 693632412101591054) (lf 3506477) (lf 3506477)))) (node (node (node (lf 204805) (lf 3539301) (lf 936830091722735636) (lf 204805)) (node (lf 3825606697) (lf 1026943869403299936) (lf 122060556255302) (lf 3825606697)) (node (lf 12322920480632667160590) (lf 1008901980485484590) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040730801) (lf 1044959918857977888) (lf 16040730801) (lf 16040730801))) (node (node (lf 1187857) (lf 102263507337244) (lf 122060555862038) (lf 1187857)) (node (lf 1369121227708629008) (lf 1035923578652311580) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 135804653068487) (lf 1026943867054456884) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783975) (lf 1022435875957178438) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893333) (lf 136348368306220) (lf 14765260832) (lf 10268893333)) (node (lf 68723570860085) (lf 963857187447603230) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025212113) (lf 9372062994310682837068) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293449) (lf 7231862344203410636812) (lf 3293449) (lf 3293449))) (node (node (lf 720663361889681550) (lf 102259816349703) (lf 1044931877553029168) (lf 720663361889681550)) (node (lf 1035945575395639430) (lf 95661001654316) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257833) (lf 1022408384407977998) (lf 15638257833) (lf 15638257833)) (node (lf 3506487) (lf 7305658328797149446158) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1253509) (lf 3285391) (lf 6125012669280108625942) (lf 1253509)) (node (lf 3020251171) (lf 1144039658134208517) (lf 3020251171) (lf 3020251171)) (node (lf 679955) (lf 8412634127599762243630) (lf 679955) (lf 679955)) (node (lf 974899) (lf 1022413883576811558) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 126450682527749) (lf 828746997992718362) (lf 11879456909)) (node (lf 31339638464533) (lf 963872580610506780) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900403601495359512) (lf 8412634134196832010298) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905641107641) (lf 15235530972) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3959676955) (lf 95662746484741) (lf 999902482375606308) (lf 3959676955)) (node (lf 4228243487) (lf 9371729702649489375262) (lf 4228243487) (lf 4228243487)) (node (lf 1892579) (lf 1144052852273938510) (lf 1892579) (lf 1892579)) (node (lf 3227925) (lf 990895281510252556) (lf 3227925) (lf 3227925))) (node (node (lf 10805829785) (lf 112155421147141) (lf 936849882932035640) (lf 10805829785)) (node (lf 14027399365) (lf 136347495333932) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 1022418280415428628) (lf 909355) (lf 909355)) (node (lf 3293509) (lf 122055320649742) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3260753) (lf 693635710636474388) (lf 1204363)) (node (lf 55528894308389) (lf 125353251864654) (lf 114361826410556) (lf 55528894308389)) (node (lf 12249124497688531386380) (lf 125351037091884) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941613) (lf 1022435872735952918) (lf 1941613) (lf 1941613))) (node (node (lf 10403045515) (lf 3473789) (lf 999890386807996438) (lf 10403045515)) (node (lf 90673421238057828838834188) (lf 918821190502694940) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16443482261) (lf 9372062977818008420398) (lf 16443482261) (lf 16443482261)) (node (lf 9224480056518695862450) (lf 15235153968) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220629) (lf 1134993975837704197) (lf 747685503234785312) (lf 1220629)) (node (lf 3825639465) (lf 138546787237916) (lf 3825639465) (lf 3825639465)) (node (lf 5570650139) (lf 9150593969139103825978) (lf 5570650139) (lf 5570650139)) (node (lf 1139548161054703804) (lf 6493920523659648335884) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10478020867438799962132) (lf 112159112134708) (lf 7231952430489609371686) (lf 10478020867438799962132)) (node (lf 1613893) (lf 8265060166213724373022) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 9371981942711529554020) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522847) (lf 666610814337318926) (lf 3522847) (lf 3522847)))) (node (node (node (lf 122887) (lf 3490139) (lf 990888684977258516) (lf 122887)) (node (lf 8486285992611741450374) (lf 1026938371710943318) (lf 1818686) (lf 8486285992611741450374)) (node (lf 130305886822541) (lf 1117018059967332396) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927727) (lf 1022407286104293408) (lf 7449927727) (lf 7449927727))) (node (node (lf 43433863667727) (lf 139647037456389) (lf 120956345892886) (lf 43433863667727)) (node (lf 131403519221903) (lf 125351036813340) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110882003) (lf 1144026463994478644) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147495) (lf 1022435875286089788) (lf 8121147495) (lf 8121147495))) (node (node (lf 963857191810515078) (lf 5234851845) (lf 120957016981536) (lf 963857191810515078)) (node (lf 103916399648939) (lf 1144039658134208540) (lf 103916399648939) (lf 103916399648939)) (node (lf 123160269340830) (lf 8486466156383682871372) (lf 123160269340830) (lf 123160269340830)) (node (lf 3195139) (lf 84671790792716) (lf 3195139) (lf 3195139))) (node (node (lf 10551816850933027094542) (lf 136348502523956) (lf 122060555993126) (lf 10551816850933027094542)) (node (lf 56630687948871) (lf 8486511167091189219358) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 124803965501452) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522863) (lf 6125039686479826386958) (lf 3522863) (lf 3522863)))) (node (node (node (lf 335889) (lf 3457383) (lf 1044916484390240276) (lf 335889)) (node (lf 11879653543) (lf 1117015861950873696) (lf 8560262142076933308496) (lf 11879653543)) (node (lf 101553310987325458780586000) (lf 1144009971319865390) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 130857723298000) (lf 1022418281489170468) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 5435957263) (lf 112159246352412) (lf 6936696432321592819738) (lf 5435957263)) (node (lf 1450153) (lf 102258474123292) (lf 1450153) (lf 1450153)) (node (lf 9076798002144061571270) (lf 1035953265466703924) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 16845946950) (lf 2039929) (lf 2039929))) (node (node (lf 10805780629) (lf 139646432804869) (lf 6936723459416915230756) (lf 10805780629)) (node (lf 33538661785629) (lf 1134993975837818910) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025113761) (lf 1035945568885194830) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244301) (lf 747674508118507532) (lf 3244301) (lf 3244301))) (node (node (lf 999887088878010510) (lf 1008908580172857402) (lf 108863462883376) (lf 999887088878010510)) (node (lf 5973286983) (lf 1026916379263352876) (lf 5973286983) (lf 5973286983)) (node (lf 15638241481) (lf 1022425976594284558) (lf 15638241481) (lf 15638241481)) (node (lf 3359035) (lf 91268994875406) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384593) (lf 3424627) (lf 84672461881366) (lf 1384593)) (node (lf 11745452195) (lf 1135033558861054054) (lf 11745452195) (lf 11745452195)) (node (lf 14430134467) (lf 1008901980485697582) (lf 14430134467) (lf 14430134467)) (node (lf 13651122103079349665842) (lf 1022424878693253158) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14027202705) (lf 136348502523932) (lf 103364428267546) (lf 14027202705)) (node (lf 93091568025198314593337364) (lf 1116994970222805020) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384969) (lf 9371864826031473524794) (lf 14564384969) (lf 14564384969)) (node (lf 1121531563521802424) (lf 1859806) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 837756402512576650) (lf 963865986829303854) (lf 936838887815757860) (lf 837756402512576650)) (node (lf 12685090993) (lf 963857187447668766) (lf 12685090993) (lf 12685090993)) (node (lf 64328477483077) (lf 9371954913417183887446) (lf 64328477483077) (lf 64328477483077)) (node (lf 3162391) (lf 936825693676224524) (lf 3162391) (lf 3162391))) (node (node (lf 15100813471) (lf 1008918475643289676) (lf 999907981276004408) (lf 15100813471)) (node (lf 15638077641) (lf 102259816349740) (lf 15638077641) (lf 15638077641)) (node (lf 13355938164704931299370) (lf 1022425976996937748) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3227975) (lf 107761669537806) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p38354 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0430e53c1909222849c49366a70f21249c39366a77f1a2434e84a6a70f20dc395874d0cd64e1a9dec8a7106d4d9e29285230bea4d9a9ddc081010a0812964c70b25914a469488cbca7731b243974849914a22a43a68747112e20e49dc47498e9221229dcc5250a4617bc337870ea76f044c0c053b5822604fa9d9c6490e754ec6299926ca75f18bc30e53ad91521d1c41c85252757102c66453a98e161cea9aac62926a94e9e23d847d0055139e385873c869f1c2c1a744e189ce1a3c27053a58c861b249d1c3790e594e86387939fa68e4e76362863b0e594e6e2b985a4a6974d2c38a53999f0a067490a539784c609742ca53958aee15ec11f5393a5121caa9c8c5210cf217fa9c7c41f266a201433c886b8e9a21ac2ff53858a6e15b29c1c5ff055e21b444d87b8a6eb1c5c2ff8897114e21aa3dbc80d10961eda940c5750d124a0497d82630b294db616e838a846b4e145fb936d081619043858235271e4e0c675862f0c3a15dc34d8ce5069a1b140b69374a71f4db43858609270633ac35b871ea71b14849c4c749107d4db69b68bf6a70f225c387536da7064db29c2c6410c364e1c10986c90e562294454874d0e8e225c41c938519d6102c385937d0a4a1c4c0b6835106994e1e9c38cbd271633ac20593890a4a05b430d870b06ce0d2a9c5c62727014e26320936ea70f19044df89bb26ee2fdc9c18ceb270e4dbe9b78838a70f0bb430d938588161c2c9b5836706994e0e3149381a6fa1c3c9bfc8970e9a20dc45292c4a6fb102c320866b0cde1cac9bdd2d70a414de644d8838a6ef103c206802aa6eb14949b9c72b25af4b5c41c5371804e06029b7d2d726c14a3e205928ea6db0d9c675536b82da14929b4d34f11554d9e33a872aa6cb15e42bd802aa6c71b1c395480b90f2202a999d33308414d86364872aa6bf096c12a9170a6bb1aa4387535b82e22bb29acc8a90e8e20e4452874d112e1c3c3378520a6af22ac39653558e2a4d4e44b93518e9a2294395534da28a41840cb8f888f7f0a0416442358c9233b411a864b06f2316a11ac23519d61efc9a5c62917ed4d1e99788a4a66f15cc94547bf8c02182c9a3826304ba08d467587bf0c9233b436486390e5a22943a688970e2233865fb836515d91efe35086a90b2a33823a5c35b17ed08de3a587be846b4d3411a89bf0546191c1224235a68e0974131933719c215c431c8235046e084c62d8ce50d9a4d2c3248ced19921ccc454874710da102c5fb82750c4a17fa3ddc7bb269f223442e534b86d64d2a9a3d347269b192c62d534b995e18443068367068d4a1e94385fea6930efc2d2482790be21e44135347a68e191c6725347854626fc2ce8242a68b1ccc99682aea68717fc41e934190f221c2966d2cd0e654b3e0ba92cea67f14843378712a67b0ba419a533b84f60ba419e53378c16180499b53398a5a1adc38e53378d6a165299ac521083e4cce41b88a710094cc641b932f914e225a3dec8790f794cb63de887911594cae06a80d3003e01f409c5329847a193c120475590ee1d52993c39507a14c9602585a9057a08fa113c03b04ba089a991c775264322543d1531f81c207ba088c111021e1a7a98ec05f00b2023c057531b8d221a7426f53198abe199298bc4bf098e1a7a98ac03902c20222989c5ad07ea4c1a113c20b044d4c460268399079d4c3e125825122294c1e0259306a61b012c1308088a61704340955309821a05840955307848200a41e9530589ae134434f5303809a0fd40445301865a174411452ff8aee1c2436b869e816b00dc05a52fd870a476297cc04b25f14bee12e804b0416090297cc241002a022297bc04b04be090a97ac00b0006000403483c10e9e1fee44987faa5e71c2436892eca5e31d3444b8716a5df1f7c3f3874d0e92225c41f85230a4a19bc2f78716a5db194439b41bd86e202fc0de52eb86764ba633e8526a5cf1c1c31986b50e3d4b96194832b01114b8e364837b0e654b861ff80888bdb17b438b88970e9a1f7c43d83350bf619fa2f6c5ed0be219fc19a887f111a1f8a404c7b310124b7e95385fd08414b7645387dea5b74abc39652d9914e211296bc74711514b5622d8407083d4b4e344871ea5a3116c2a847e18fc21f9c3a38749115220fc39585f50a494a9e31592a6a59f0dcc321827b0e624b369578338a53f15c43568625253d4a86385836725421c7a965c5750b254b261a4834b0d12182439252c784320b3c14c52c58c82102c961c72b0cea1482960c17125254afe1ac827906714af61fc86faa57705dc19e52b9a4fa2112390c7070e414ade2ba83b90b354ad6355862906c21c42959c5eb0e214aae0b792ab0e9a225c389866b0ce24ac63978337255f22a4956c89b0fc14aae3ef88a525530cdc33b872ea54f02b414f52a585ce0cd2951c7070e3d4a863048346a53f08842c3529d88b615322a9c1e30aa54a6e2f88710a53320dc41c874d0e8e225c45492978e1e17ac395529582ee09ec94a85228e4718dc38385310e454a5633e833c90331d9c4498818a527102429252918e5e22a43a38839081218ac946928f8cf21482946c64304ea4a2e39692898bfe22a4943c89b10d94a16384873aa5070ba419d528185d6090293fc177067149f645388a4a4f71d244575279815a068293bc39907ad49d620383bf08a549ce13d827917c5) (ReplayFast.packedGroup 6 0x273c49d86c50c7626dc9aa4ed5806e00f476a4eeb8a2212a276aceeb1daa105c6e64ef58ae22a444f68a7f141e1b1431d82dd0c4610244ad898f04f20dcc9454e8d83e6207c43b87a68ea722143a98068903b20740344d278b0a1c4452bc851111a227234ac15b01111a2e4a98e8d0d2a18343328d270e121a2c34182e128324b9437f850d0a36295a76fcce313ce1bfa449c82d0eff224c3bf4eb58a360222715d4071079279e0b289e68d2b011c0268eb50df238ac76f869490fb226c43e867e9dbf3bac76f844f1bd11a5634a8049009a1a2c2728a171dea12cc76f4e2b809238aaa20c4b3142d3a364a98d27288e1a2c34194410dfe197474692e49e0b3c143c14e8d9dea3a8434a868b0c3218340248047009601347158de91d1a0b1c76f84e5054e12cc4bf5451a892048ca27c82f0eeb22543ba544788da11a4a23544d86ae300aa25cbfb06ae3032a24c3e509f5511e2998efaa88b353c3a8483190622214a21c7a503e95106a20846d0a021c2452b54418df2179c28b80891d6b012c0248eb51c560c2c746543f820a04c2990c15d026d1d76990875ca87b146ca1dc46d011150de44687d2a86b1ab443fc88d10fe19fa3e4c2fd11361f22a19c885106150be3d0876791261d9aa15c8311e0b22143d24e918d8a18ec27283bd0e664da42d04e63a80e1f92705c5010a79209e36584b7104e168240dc81b1a9f22543ae4ce382ce279e07d808892a70e3c69386930d16183434186610cbe1bf4a1a826b01fe254c4f38089261a01342da8d4f1501254e4a989e7807600f47828e750b023b524dbc35b06ae24ba4a9c0ff0d061a2c37e826b286a1c24349860d0e160224986801d009a16d41bf8ce31a9e279c54389b712a608841ab836f22e9353e7828e8d0b3e3b7a1c7cd270d261a2c30686831c160e3c2ee86610cbe164c37e859504d603fc01e8089003a338e1358224871f349c306838f19c609ac2f386609a4f1a2c30686830bca197c1fe86fa99c70e3c705942b19c650bc3858ec505c2349a671ce0b2856183438586650cc2174c6718ec51a9e50cc6554d4f86ae50da693cd2725ca27841ab89ac9a4f278c1ab89b099c71164384870b1b42349c5398a751b3a022431d846919c635ac6a78c41045a102c315827906a6398c9c7828f1d2150e607e8088871f382ca15868b0d061bf42f385e5071d50be5398a7528310e3e762838f286e0d4c1ab8c40871f183438589e313c250bc044866501fa0e3aa1bd43719c5382ea15868b0e161a0ca1a85dd1d8a0cac37f8eb502c6382c17a8ce3195650de1ad8bf2a86b1a2c34186fb02d21bf2a19c361180950c628b86fe94af14f47804a5594aa295c044542f93c62784a0c542da80e1f32a15c70b06d150a627d875580d21d54419481d903a1d4aa13c3e902a6152c27d846310622076442881ca84b0dfc3305423808e0b3253dca7914f60222a10c0f30111507e0b48088a83b0b741c6541b8a02138a41fc6c708e6148c41f884b0fce22bc19c81858bee1cca0c1c185003e060aa0cc2e105be0222a0ac64b059114a62f7870e895b0ce49ad8528894b129434384aca7ef0e6c1ca84a2a7e70bb41759376a5db1c2497653ab85d205dc95d852326b71fa43f68840a6731c2436b864d0e6d4b661b793b8906f4b6441b47478d9e4fda39dc707267108d6a0a941906a21cec657874719da08d430f8715112e229c41b93f3170e4eac9ad8524a8331cec657874719da505e30486050c024f7e9ef8736904b2234412473b8e7650563178ceaa827212c40b541182d209aca07c0ff011150360ba92eaa8171fb43f4473b8e762fdaa04c7d5280f21e442f474b8a724a1239dc73b114e225c3a553418bfe4d043f2540586de4cf2a01c36d06691cee3ef827906b61cec5c3940182ee4a0a39dc8370c0a1804a008ced0e764fce29d93f2a8030dbc13c835b0fbe4cf2452c8a50fbe4ffe396867706694ff696e88968e97187c3a58714a7f705dc29252c98e164b229b7c89b108d203e453880ea69315cc9a44747999219049b78746a7f30dec9dc53918d8a18ec395474d81e2033a3a3c74706a24eac290866f272233ac38988970e9a22949628cc8a7ef04bc18d53f5877e16823a3d39119d61d1c0b6936790924d9a3a3c747278a316a9c8c74718b64d2e140870b06ce0d1c344871ea5a7074c04f8180a5934b4c1a3471f8c5e1c7a948c62b015a4b52670c3fb011121b641c886d27211d1e1bc86430d921ccc452874d112e4d2c337874719d63384389474786f2190c364873311521d1c41c8cc9081614940b6836725922fdc2989290a6970de432186c90e6622a43a38839114a1d3444b85230a42102465e934b19d60d9c9fa534b99c24d2a9fac16d0a624b229f9ccc919a24fc620593ef88e614823c4c8930f114fb63d393eb8eaa01a29f4c86d113620423eec8430fb94f9623984b8846b1c2c9d98ced27ca316c140864b05ba0b1411a8cc8a7cf16b42f453e58e164ecc6768379247d4f8e3a687b0a7c318c432f53df8d220d1a9eec16506594f6e296926ca7b302b45fb53d78c961992438c8710bfd1cd63248734a7ab192c16253d3815a3e729e8c6d90e694f3e1df925aa79b1d1c44c53cb815a3e629e4c36517ed4f1e45288a90e9a1d1c44b8839267f4cfc2f78714a6b310243139358a78b1c2c140834aa787)) (q (ReplayFast.packedGroup 6 0x16e62bb85b88b6f15dc2db45b58aee16d22d9c5770b65089601d8224845b00ec1164229807608a2115c03b04550eee01e83ba868f1c2c1a343498e160d221a5c70b06950d36385834c8b2f15d42cb459b8aea166a392c7070e491c76383871ca8ef011ca3b50558076415230bc62d0c2d4e560259394a4ff0d6c93f53e9a7d217fa93fc17725de49faa45c291051a3d72a44c7090da21cdaa43c6b30df9521606680a12907028c30e48999136226438854818dca2224a3fc89b11321c3aa3ec69f023a51e223fc47f090200aaa3dd135243e152c91054798c2a51e2a28c14f006a5142a3cc61301524d9293dc55708dd168e31d85a28e67190422a8733102f49ec40b547781e651c21ccc39907a151d6342868d0df551c605180cea8df011c02582c6a65b190c05f92e3265a0ad2a35c6b128af177437d54318c4a088414c513fa27e4f8e02684e0a73f18fc36287329b3b15c42b98d9ca6df101c22d8454a5f31acca1852bd8d8a1b1c6c2519d9ff60a9c8db45938d624af42c95191a1e606347b451638daa1acc28086fea2bf190c31d8c9aa2bb1404270513f8daa1384271839b07a13bae23c84a88e0b1acc77547038e061a0438251399f06416c0cb913ea22b0fcc1fc839c9d6b146475a50e98316065c79d50e382ba056c37f508f8d66122434f5089a0e2065c7cc505580e2007411450399f3e415c22790549a4f3fdc918844f245927ce89c8fc3089e44ea4f2d0e3211206d47e4485f8032006c0c044518d66145437d406b80f601e403a807708a201ac43685d3211e217c4f247e98fd21fb4a2b49e580f601e403a807700d621b42e9908f25e6114401e861721d218a44f289e1135a29a453c82790d560dbc8ae49e580ea01e403b886d0ba601ec325908f0b7a4bcc4f289f306de40e24f9c6a90ae218a44e482211a4d279635485710c52266c4f289f3044216149c8927d109940e631486a9207209e488a89c9136a457631d88a4a22b09e411082e722c651ba81cc03b2072266a874c07b00f201d403b806b10da174c84792f308a224bc4a8893512c21aac1b7939f007a185ca38894aa11f0b74325828125f20b124dbc5730c7e1b344db47df8d5209ec1b987de80d70e3c0358450a07308848c35031a6de22627a7c1ff071926de11885a290bf26dc4cd836112691f7e32188a48e2f00e401e946a8b4b4f8c3ef406b80d601e400a823d28ca00ec01b803d0c2e37342d2871706c225a44e489b506f208c48b082951ebd1c5e01c803b12522584497895106f208c48b082f9206d16960358079002a08f401b803b007a16947a786c90e2e25a44d689b50c8609d41bc8571046246b48b08f5f0b020a3c2d187bb055d1c5e0358079002a08f401c803700761c5c4c28a6906f208c48b091a71ebe40dc14782f723220dfc8ce47178c52088417286ab00d601e400a823d0076217c38b82fd060e459a38bc7cf0fda228c38b4f4f807200dc01d8995139229e45428221046245848af90311e9e0ddc49189050322065c874911503860e04847830922b9169601d892912c224bc4a589510c860de436486ab0c4208c42d2916090bf00ec8c347d38ae221343e3858505fa16f418e86fc8b4b1c441728571113e227443c888d10be1f4c2d285a306260ef42de858105ee40e2a39c6a928e3188438854658aee5192a37c571109a1ec42c282990b7a0b3c3305091a2de4244185915e8f9b1f343dac8790f6951b68bc905105ee47c2a35c511094951a601b803d08ce1132a33c1911c594a9613d92a4a8cb174c3698ef4a8c7511411782cf055d51868178f4d0322439aa2dc22122f151162e9932f8c8e1982978c4730a452296388932f1149205643c8814a1bf417c7c3819722853d1679b8f450322437a79bc18b032e3cda42ec33510a74bc43ef44c189821a7a228c4510ba629fc2de803d0c2e29cca22864b12b60b749798a9110ba270c31d86c50c4a15c43568585109a214442988a7111a21e43ef88590f661f342d1822f058a09cc14089ed05ce0d4ca2d545fa80a0dbc96d545d85de1a7aa2dc33b053e0c0c0c88900a8b309ec1b58334a8af22c49ce545585fa514e42988790f995116a22807900d611442e98015047e263c53f803b0462459aa23c851111a1ecaa22c9c3007a185c539822112b54cde3088664a5171ef43f2519fa0a60bdc8f9445188a200ec7398451007a185c5398ed30b023c0a833c2491d11418ea228068a07300e401e903920c6167c8335163914e1f7c19a4fcf807600f48ae91a30b02467a77ac6470b691cd629d873488a30e3c2288a911b9b1b444a9c6490e6d1146516845110db192c16e866088a300f430b8a7300d6005403c895b08a229fc3698647047a16d2228c07900d600542ce823f00f6005c1e88625131e09d4008807501a200ec228885d8442270a228c6c50c820de41188fcf22c6114499b46178aea185a345c85d111a204a30bc6b10bba164a1c7c68b12a6174c2de838f0e121864306870b0c2e116432e886d1dea37344b04ef58c4237349c0894090db15c454889ed14fe256c51682790d8a18ec312840b10da226c408885b115211542d18733017a0aac11782c7131d3b5628084de9b9b00dc01d8dcc9ceb21e44294dcd9d4239d41478dcc8c2f1a2c01b803d12a6174c1c787090c2e18343858665088e3bd476a8a13140a) (q (ReplayFast.packedGroup 6 0x207640e8460aa974e24457872eaa731af4a9c535d8c424d72aa4c3410305551e05080d4aa8b0a1414393a6aa87026c05a55418a5649b29cbc6d3272d54fe36b953d8c9a1cf2a9dc4730d8e54e63519353a53214842f785f526a61c3aa9bc847108a54d69e6927d252d54ce93e85210bea1caaa98c5bd0df554be01082eeaa5b18cc2e8871d0df6123c96553978ba24e5aa90d3890a454e5e2d985b90c02193c9cb9521047954ae27586e4aa534d1c38855278c9e16caa92c20f0449548e36985d10df61bf42758329096e0ef42d985b90c024ca4a90c20b0b29547e1ca83ceaa3b52f422d94a51141546e9de8520a98f20a4437452f8a5e531aa8cc87f10761482a8bc6212701545623c84a2aa2706a4861514ba2a2452c2278fccaa23084ca87c26304795436109823caa170d8c388550987461fac03455078c661ad438e550590c22212a81c84b110d178e2de86e48b27178c2c954fb8daa142c043808501021acc23c845126060feca7d43b58c6a0ed49655501a71221baa65c633299553fe04f80cca9fb1acc28a86fea9f712a4272810b026d53e69e68888a9ef101c9ba54f58226509e0ad8136a27f1b5489f815b026e509ca79c02707a153c635285bf0dcd53be28886faa9db1444a09c6b30df52186205847310b621849bc94131052149c22b81b5097953ae16482cb04fe0902a74c4b729cf209441d54e58f8a1d42a71c161025553861408346a9bf535429254dd813e03528adc1110255454e8ad91530dc644baa6dd15921b606c491f54d98ea21f1416a5301a60249c2a6bc52b0add53569988710a9a718a438854d18772128a41bc1e902e220daa67c73f0ed1533635c92caa9971ad496554c98a560ee423c84fd0d72128aa63c6370e39531604f80cea9874cc497854c18a221c0a16dc2db05b20222a5fc651250949e60f49278906f148c41b854ea97b189c387543f8c6a50faa5dc6d925d952a631b86b7295121ee22d887aa5cf0d9c97354b98c661ceaa5bc6a3296b189ca5193310e1d52ce9fe8338a96303cc06954af902a20f2a56c4ef24d152ae31b94a98a621c72a53c0fd040952963a4854ca94711cca50c4090a414dd613d835d26e9527e88981a921b552767e681b11f69526e0f1838ca933099411654978d5e1bf2a4ac40b0a41524e08a8136a90b044c09b543f8d720ee4965543d81d60b5e3a887c505ad509e27084df090204daa06c4ef0dc94fd613d833ca7bf099411253ab835e4562409c813104a12da99dc0f101a54cb61be923ea65709d44285301a41a1b8c93452ab872a0f4a94ac5bf0dc94a062048850a4ff150491f47d38d5a1f4a93dc267260149d61b892949e6f09e493f49e7808e5212413c573104d229e235943c91371024a06489586da4eaa446c3772659164e2ba8592911703a4a1348858d964fd2441c70927bd22061ae92aa90f718f493a4879884a49ea2d1c5730b4521de0cc8f3690eb0104a1f47358e121cd2439c26b13cd21c6025928090cf0124995485986d64cea2c1c5710b05048601881208b4315cc2d042238066088a1d2c03507490e8e01a83a2874f00d41d340b3805e02ca057c02f015d02c601780b082630104098412580620492060c03f0181031601f80c4818700fc0614233808608ca093c031024d0ea601a83a8824700c409143c3808a0f0a1e2c04507890f0602283c0878f01141e3479191361e42403c89b100d213e44d884e8f5f229c3d7484b914e2162411c8a71045003e43b800e8feb21dc3fa476190ee1d8240fc87710cd1db643b876c900321dc40f47ff90ee20023a0c8850e811fce44287f28f5722143d54783910a1e0a3bbc8850eed1fb644287fe8fb31fb43ec47cf8fda1f3a3cfc7ed0f3d1e663f687989053212c414480d909620323cec84b0f391e5e425879690a321e44384843911a222a3e5c88d0f951fe644688508fd71fac3fc48358fd620d2410c7eb1041200e3f5880284fb210c13e4869908621a23e2c8430f891eb642187ac8f53210c3d4473f912a1cfa3f8c8950fe11e2e44a878a8cff220c33f486f910219fa3d7c87b0cfd17fe43a85fe8eb321cc2ff475790de17fa13ec7af04f901a63ac80688ea31d5c034474f8ea201a23a1c74f00d1003e3a1800e8e8b1d1400747418e82003a39fc73f001d4b361b9864302ea09ec966483986ea05dc19b867d067217f433b85f70e5a22a444d88390a4d16162b885848b0f15c42c34399809a0e62a38c04728e144562bc9114a64301249904dcd8e1237324a9c70912a51d36023874c9deb15dc77a54698c6251a21c7c707071d4ece38493b28e3f1c1c38f53a98ca24ea29e8c70927a14c9612f9324a653012c994549181ee02d29cbc575272d4c9e0269326a76b01249da548f8c824d8a93bc04d24ed4c2601c9308a627098c989530b80724c2aa46c099016908f6025823c847f012c11f424180960902122c04b04890f4e02683d287af01341eb43d1809a0f421e7c04d079d0f5602683d48e731c2439c47378e121cda39ec7090e79090e0258242817300dc05c42178af6085a1cec579073904ae01c812a81a3011c06840d5808e03522ddc5770b7504e602481388277012409d413f809204fa09ec0490279034e02380d2819b011c06640cf808e033a05bc037016d02ee01b80ba826f012409b45958aea16522ccc5750b31) (ReplayFast.packedGroup 6 0x199e33486010ccd541631884670cbd22162b98884959b5a8cb438adb2a5a11cca5a8acd0c62119ca828add0d8e4d4aa82c6490cbe2b3c4a993390b7a1aec56b863d2a095a8e0d384af0a7d5a86357871ead3f1c3c9989494aa0b15cc29c8acf15320efca8254818d8213bca40569da9f21b92b4dc2e50d9e1ebab4cc15b02795a5e03e8136ad2b13ac27154438ea6510ab49c11129c55a462038452ad1f1adc951568d81320d2aa55c6b329554ade35c92b6ad175a1c56d55038dca540c2d056898e5a17dc19a56878c5e1ceab42c5cf0c8e197a284c1f90a1215b2b41ce7510795a06134822cacef0b943d7552daa5a59dab39c3fb077554b6b3986332a5a1cec569567fa92a59e69c488a10e2954b6a969673acf22b6aa96d67315ba59fc56c86d10e7259fc56c967315ba2b3c3379681153214ec568840b0a4220f440a8ac92ce62b7436886a10d5a2b54a55952d159a21ec56b5681acfe2b64b398add0da25a0456486ad15aa1404a355681834e152429f5673ace62b64b3fc6a7159159ceb39967795aa1ab45645673acf22b6cb39866f0d4218cc38e94a1271222bc30b848f28d61b4cb3b567d88121062b3dc279066959e63558ac8acef4e4456b5673ace62b32b3ac279156159ce350967329562b6ab39c6a30d522b6456a96718772185ab37c5bd287d1c8635b8720ab3b2094ace566d8b1e12a2b35c4790a39213e4278888acd31aac1ab8710accf0d945ec455388b2154a431c9b70462218c3ec831aaa1b176ca8685baaccb1bcc376869e84470bdc111566382b61bdc37896618276045e08b81150d3d597e04b80ed0169200e0068007089e030c1e0877190061dc2b2ec27f2cb708ecb2cc64f058911360828124888b18043078446888311343038444885b1104216861cacaf0bac142834cacab1f743bd565387b60e4c0919633074559462cf8232ac9f056c130832cac9b00bc07287428863162421883baac97182430d8448ac9300940108186ac8f065c09156458fe20ea42be822c9063041c0c5812280bf019c031805f106213d2b17c3fb0c6258bab21c62d0bd159064018786ac7f152c934476587461fac3b2563d81061472b1dc07d0a3902ce04980b32c0558e61fa83d4ac6f1a0434784a6ac6b18043078448ac671fac3be443982ce1472213c42708721872b18c253006601040a393ea892b121424a869eac5f16241dd562d82321a7ab15c10502451ea62c682288ec7097411e406580ca018403382230f521dec3b196298242001c0575627899a04eab12c6f9065958660838191024502ceb0c80b2ac4713641e75621813202dab0fc0a5030158763d4877aac37023406180b12c33353c3b45617824257bc09856158db21cdab09c08d0189584604b80ed019d4ffe93e92dd27fd583e339867b2c1b1cb4b05d2af06695826132822899c300f46704df3806200cc6f956078d8213bc25b56058f5e221a2c1ca570b05449606e80db2249580e04980c2ac0303a406f8fc0abff1d4443485cca5671afc35186e7111e2224a0393cd25661682955c3ef255557f63108629185157ee36495a6911b08c444655f986ca20463148714900f20444039290abef113c25e55f581ea02eaaf9c159027957c607780d2abdf1dd43c055ed813206023a2c0ed017509f613e8744abd7190c3964fc3836a3f0aaf4c7cb05fd579e1a782ed027d579612a93eaabc70a0497695e18d220d3aaefc6a30e2557761a4834b0d22184439b55db8ec21de2aecc281069d575e2048420aba74facae955d58d7a1cbaae9c83309ed206e40d80b2aba3189c38a55cf822604e2ae6c2e50629572e45788a10e621cbc2f5866b0e1d5726308834eab8f08641cf859aab8b1af4ad355b990824e24a0588af2b714d163219344ab8702b421055c184421ab42c255bf85ca21faaded2ad257556ee1be872eab730dd4398872f0bee19dc19e556186fa5582adbc357254955863218730a82f0d9cab09417254556d607d8204ab670dc413d92baab63088417e54ef8da253baad7c40b0c8a115aad6c3410d3d56ae20493faab534b5c2924237817e101c15a82370bfd569e38793470e5d55ae1ae81752ad54e7e1bc939ea927140435984790daa458c271869f0656524aaafc739250a1a44aaf53978d624e5aa7dc5f90a4144fe8b1850129f644faad2c6290e1d568e36c8738ab431b4439c55238d62548a41fc175107d542e355950aab3f190497154d58c4e5352acec12f077e12f2acdc6ab2b334a649b3558d8d9205d41b7958cab2f055c09b5595a6d226daac9c6db0b6950263668231136e502418955918ae61b3443f558f85d608f2ac6c8490e5d53ee03d94faa6571914995558b850e0d2aac4c3632b0f1aac389558584f20d6ca0042b1817e1914158557382ee0ba4ab955838f5e225aac0d3bd0a494fb69f681eeaaff0c748b1556782ea0d74ab3557d85d21d1aabdc395095155e611891b68973531c25c5577a6b61492abac6a3297955ce44a85230bf65402ab8c12f0d9e4f92ab7c40b017e191422a556d85d20cdaab5d2ef066d55a60ae813caacf4bbc42c556584c2090aab1c07f01060812ab0c6810d121cdcaafc611068d557632882811105556e23c84a6aab34cc4292555782de0cdaaaac159026d554e173833aaaa318ec1b2935491030dd4440554f84f20ceaaa6c3eb04b6)))) (q (q (ReplayFast.packedGroup 6 0x8a43d4966caf0716741205781803e02d2bbfd6dd09e95df60b49624aef716b412057799e0a07cabbbc1912ecd5dd699181eeaee7113c230577181ea02d2bb7c43308dd5db632893392ed75b6c162576981ca105c0585767811e02c2bb2c26f0111573e0e195ceaec717743168660aec30fcc1e7575f822604ea492c10b2c4d248e492892301115d761fe85670a395d6e009801b01115d66008801901115cde0e89736acab59540935757808206a49f65755822e5cb2ba9c3fd01fa11baba8c87d10b64e6aba7c12b0d660442ba6c04507265422ba5c26f0bd120c60a58830ae93026c04e861cae6f1324b9b57478b1e0eeaba2c2ab01815b5612e96d4ae87113c0615741836a0a9c060573f836a580ab8dc0312e355cf6018814f07d25c6ab9dc3930b3e0f0ab9cc52d0e415cde0ae95ceae6b11e4274481b806e03d4044446187c6037c20b808d1036118215cc2b9057e1872b99c1d12b9d5cc625981308543041c17b8120852f0a5c2f882a0a85707c4a1584f4ae5f1564102458d8b1a089ab96c15d099204e2af2c033029201041f695e4ae57048ca2784f4ae5311e428086b309515c9e237863108955c9605082b901a15c8e0f893230245547e1f7951ea5c303fc9705721857608fc01080d0ae3f00d41f293ea9e33024c060487790ee3c640c78f22ae2f5c5c0cd818f1b5d5c762598e249d47027c9b24e5f9be2397c75182f91bed5c3e17a814d0241419eb8790671ce15c6e9f5877902455c66076809701995c5e717818d1b7558262ba857b2c11378607580dd1bc15c5629883ba9bf307341664df1ae2a37e41798df0ae2b0bd417b8e60ae2703cc04b9711886e02dab87c255049e3972b86c0e101d2370ab14c7530e9e1d7c3ba9628ae17006403680b6ae13025c06857078316041ca285705854e3792b81c7970fcd224e098889309e95c0606c93ea8b5f055c2d756ff8ece03023aec75d03e13aae2ba857b14dd3a9e7558ea7082e36e2b7ec01f016d5bee0a28130adf301140208e1cadef039c16b56f5803e04aab79c68d0d3215dc2bc83d109c95bc67818ef30dc63acab77c5770af60902b76c33b2dd717f429356e98aea15ecb73c26904515b960ba92f0adc723444698088adc323344678088adbf3bcc774854b1cb55b5e217966387ee0eea3aac0390ea94f9e7388e0705ee3aba983c4330945403e72f85811d4d388e12082c49bd303e42374a6f84ce08a24dec6ad0b020bf24d7ced91dde12cc7114755821a02649b245c98816149226ec3f527cd013e020804f1f69014e3aa84f480a3180430482c8809f37a46f38045008640047ef84dd0b5a16c44d7804f0df61bf42669662809f379c6f480431fbe011480084dd0b6226bc08b804f2c4e401a027c9bd0afa010c7ef964f1fde379c6f48045200213742d889af022e16b4807859d00a6014437185c9103e20ccb6f804f027526f60218fdf2c9e3fbc6f38de9008a400426e85b1135e045c2d6900f044e3f4c53790070dc626f4b6b82f702563e92537c0431fbe379c6f48045200213742d889af022e589a4d7c0452002010c7ef84dd0b5a403c2d88de91bce1a2435986b92c9e089c7f78fd314de401c24a84991ffe26bc7d244dd80863f7c02290011bd2379cb708241004a084cb7184dd260e04eab71c0452002010c7ef96e104820094b13900725f63f4c35986b92c9e3fbc537900f07ea17a2537c6b90d6629bc3718fff137a128417b8fa4ac4f0574b1356e180863f7c97d8fd3008a400404380832dc2401c26683d3004e04eab70c0431fbe09847f78263201e020c27586e30e0626f417b8fa50b5f042c095404f809e014c0ac815d1f9a401c2d784faadbf0114800804f00a612bc26684f7200d4f9e13193e694df1b8c2c08a6eadbb1fd441949af85ee16044d744dd89aa137434f5307810a020c98356db84c20902b6cc10b02ae04ea801c5ad0b621bea2d7c0431fbe01148008de91bce15242a59003201a0fc4b1184d926220f5401380290b5a16bc09d808300fa08f423786310cc20adcb6356d782ae056c7d282f71fdd5b561058224ac0f11ccb0356d38452089c13485b4ada30bac1428346ad9f057c09556cd8b76543c2d951cd8b3609a4965517782c64c2a7bccf7922ee0a3c8e656cb88d203d422443ab8c6211941d58446ad9303bca7f56c78cb6195c30e56b78092011c0f046778cee4eccb5b56c588e6149ab61c56d0402080cb5f85e52d83199c1c28702ad7f4b9404485e70e055aee27e856cad731b2439656b795ba5ae444b927d2d6d5ae656496a52d722b6a9a8d351110d5ade56796b38c824d82566c267045919de56496b315ba2b3456896b715b25aec56a8ab10cee2b6c31786af06ce4a8a33bc62504421b54a9692b506c2227c44e88971cea1f2c93e8585272216f456b86470b662b3c26286410e065aac18e867705f95af632385d30cbd5aee36a870b0aea18b435885dd28d6165437e931704ce0bac11256b7ad4a2b6cb5b88a9279a5ae695a8ab0ad6f5acc56e86bd0e56190456756b5895210f425356b3959a2b44b53c6d912a52b365668a992d4e2b7429c8ad32d632b3c2399495107620942398dcd26722b6456b83bf2c0d5abe363847326a55356a6a94a2ad5b18a4b55d5290e555aa6239969ead4f54b4367847326a62b6cb52c3672d471adc38f4669a832) (q (ReplayFast.packedGroup 6 0x18bc38e482b84f250023ecc7d9105561de144861cad2b04b4b4a580782ae601a9c1c5730c7e08c49c1587590fe4de4a7d5873a5ae5252b07c7e330e519feb07867f10fe502cc39c8ab2d11583e2fd960eb0e3077c0ed809f01a161be205932ab0db192c9e1586b87ea1382c34c57308166102c33c7090ca24f0ac32d15720e6065c7cd44ad82ea12b2c31c3430c3961862e7866289cf1b6429d84e6b0bf069c5d44f33833a3ccab3bc6c32ced617632685b2b0b71b64328853b0e79616601e803b0b35416620398429f033e0489e819720b1615e2b9863d08162142963d2c70b2935562df8d54b0ab1f3c4515853ae9202e2afbc3ed09f1070609786cf2bee0702c28c6d30b65613e34486910e0161362038850a9ef189c32294f6b09719144285849809601342dd58478812107ac22d4c505911d7604780e1031a1d72c09c6cb0ae6102c1df98130eb160de2b99836a8bb009c014945cb08715cc31e8850b08318f4435583f8bfa0ceab76d3bd25ba5bb2c1ec11b030d60ee9de8526b073149c2fc887eb06f1b2c43f58359076210443f940b0bf60cf2c19c3bf10c22212adfc6c32b7d3bd636d8ef4a26702b4315829ca09f101c21040b781ee02da7bbd04f1eee065c89958318c562142c17c19d22650e5e1cb8410b05b102c29350f1979e08c45ba443fa07e43c40c88f66885710ac21f861cafc315cc36682312fc160ae2048526b0535d2405b58278f5e2132c12c0f70175608e3078442b043174436985b4a6e3008c9b850f9ae925242824c5bd043216527b8d04921f206447b843cd809a0f34015581fa686149ac0ec0f92919606ea6282c2b033012402381de8e9b0b143a682ccb02f0bacbfa834eb02b473404383fb044a1652ba8c63d077e21849cd486f8d9e15cc1df975110de0c44c09c829097947362cd91cd0449604614791828bff10242ff8851281620f444d537ba6c611cc9bd580f813202e2c06c27b05d21f561188313055e1ef43ea580ba30e0a547c458098b7a0c743735807821604e2c02c5bd30070b3c33345858c421aa42c25801881255649ae54018e224ff4a0057ff82e24d9abfec62f12a61a0495157fb8c4615c4110827506be21ac3d892a6aff316fc4db5463a8c65192398c1770e621cbc2fb85f50cea12b2bfbc711268e4fe2bfac021004a0602a6fc40929bd5a3620497ecacd302b41af8f52813702e404d968caa5354a4396543b88d650eaadbd66927fa56dabf9c1ff071559ee17383532cf55fbe19186c30dcd08de3228236aea315ccba847a984de1ea2748c5731d214e3e204938e93cf0f944f3572382965c8aa27c14f289d5d361ed974caa1b1a44a86533588124cd293dc03b24f5517e364945eadbb0f7cb6e57cb87da5f2abc9c0df2f255e8e35e97a2ae83024cba040b381b202ca401c0df1005565e085959690c71b34431560f8be6583abf1c2e92fdd049e0a68126a8730124a1c42a1829a0a82ba1c0df2e855cee1f3973a8b53098c2d4573182925cc2be8c1c72e5d5c860789720ac8f052cb23561b81b2586a226c1490899594612796508447094c11145098a6e1422a78c6bf29e154f636b953caf7b0574bf1577d87ea5f42218c3ff08615dee1fa97bcaebb059cbae575384de5df2ba3c3fb2e8d5c96131977aadff159cba943ab881a0eaa442c63d11095a163169684ac470fc4b11561381b2584a892c0df2249580607596008b471b142d14875828621d239ac6d90e691f0606e82d52dfe1f02565c67715955c260789724809f00fc02740ed81da5c22bf8c3f107310e3e302838ea64f0fbc99357ef84f20dbc19a572b829e5caa1dac5df07695fb60ba8524afd74e2429257e9a6b60ceabf3c5252fcb4b5c39645eb8bd617c4b06553d8a7654f2a0fc26b283d5b760a4839309660e9cb6e84f6afc7133c09d57e190fa1f4418957df81f202ea2ccc6b90b3112861f883d4891b1234250869eafbb1b6c2dc57db810e021411e802502755f6602081490ea55f5e3588594afab03c4068972529050b0614182c129055f4e2958542afa316b41e857cf81e65f360e994c4af97096cbe4c1550ea5001601a87f30ea600141d157c781ee523240cc0f129fd117e40c845e824f0bdc09357c581f210dcb1057c383563c62970c26d25c1029605380a50c395f0635c962caf7f0a9c55857bd8b4e0f42bddc02904511d8e1058762af7303cc237577f8c621872b3ec6272cf950e60ac943893cf5dfc1d142b9857203c44f34419880e1062297c6af0a5d560ea8582e52b055ede343868f0dfd58ee1f883d085970204b1d42c3859618441614ba9af6a2ea429d8d5aaf6b14e429a8ba6af6722c439857b1a6ca1acc1ca869f05d600aabd7c89f1cea161abd6c15929095eae07794c4af530b74a0a433786aa0cdabd3c0f529195e96318826d0cba338422157a38d465aaabd0c68f0d0e1beab15c1432c555e7e26c813889f34fac41984f8ac5b18b42ca411b823658b2bcec08d2f394ade31a92b6af3b0364058579b806a0f8c9f5475d8eba02c2bccc54b03e55e5e1f98088ae87024cba15757828a5d5a088c6f10dee0442bcac0ef2eb55e4e0dc9742af23072c102578f83aa5842bc6c3f1079d5e2e0e69610a89f048ca2784f6ae2303e4b88578981e6033abc3c08f2ed15e16b2083c4acdb059c40d45a98b52192c11f47a9aefa) (ReplayFast.packedGroup 6 0x16f4ae047fdb2be34b468393d132ce34ac0d384af0ffa52a467c47fd8d7a1cac4549379081622bc3a488ad102a202c22d936f29424a74292845308ea11dc2788093078a1ff43c5996502f1659e683995f1a5a1cd469793d10d921cac456880b32c614c467c8afd32cb4a4460359638d5e5002cafd3d132be33e439a8d2f32c634accb2889724fa4d82cb2d35d2ce23492cb1c7351a5e4f4435e872b11524f34cad59618c52301acafd95f0e6a34bacafd38b1a0d165635c8594b2bb34accadc6a32b4a301aa2bc6b90daa1404a2b595982e2444acabd635091e1112a0dc47928354f4631c995718d6190c697853b27a1655ec2d8d2f0c82341acaac25f04220adc11e5953811a0302ca8c13d026e1b5408b594f82be4c2aca6c2ed069d652e3bc8124901302b43158808b2935a146d25947907a202caeb5945803e650e03e812aaa03528c2399500b28318c4aec869b27e661b2c69d2b506c20884c69889cb0d361a444b593f8b0a295c9ae593d8fce64ee9c4968ca58f18b4c4d85cf258d647e318991eb2730414b8d473186ea1cc2c36c70b30d960be0cb982eb02f0a14c0b579381265e4aba0c0dd2e81200e1ee8802b0c318b4c3059378d8e63b2ae0c6252b8153be35994eeab071aacac157b1809a5ec2a2ac6252b820884a2a59358c621982c99c5cf287d1f263e48888909f18942df95c1109e53c2c98c14b2e35534623c84fd29a1326e6468c9b077e320ac97d87101e2077ac96c35506b22feac95c7e528b142268449154b1830ba4c609458a68309ec9a09458b2530db45bb592787fe5ee2c92c62d0b9e648e36d86470cc2197c2d982e1079611bac90c3fd08dd59d613d9674b0bb1b5cc2e591f88ce19922fdc83b108221fca0585fb06755e96318865f2f4a1992415c629105564760ae9870b237084412259198ca21d2ab81d37927dd555e31998588b2f173c2cb527982de555cb819278b22f01f42375915908e15329fed3fd28b1644e2de98f0aaaf0ba41b69556aff30dac62f47bb84621eecbfc53e9880e4fa2a2cc2e928b1631629a95a2ac2f0414b0b57e784f60cd2b75c395077531de95693792dd50bfe96c86c306de0bfc63b88a9255a0ba4bf398c5158964461fe82cb08dd642e07093ecb0631904c18569188b65a4263bd90b18ee0d74c87c357156561863239860b21b189c3108b0aaa571ae4a1f83b90b7a54ac25148938292224a36ec6dd0d3d0cde0ba8336b09b189cc2659098ae2188cc84590b86b631dac84c64304f62142c11c6a505d20c8c110967b06a6634c3f157ef8d4e5fba17fc2ff2d45571eae392a6afcf05d43f097e6aa0b18c4233840107f2608ca82590787ee128ac39d87331d96416c4d92fab2070124099943aafcf0cf42fb85fd2fcd64065e79685179563fe1cf84aaaadb102cbf6467f88b619fa17fc35118ee0bfcab692d8b1fb4c9c272467f8cfe4b52c7dc3ed0ea51cc641c92af0e6155b645492ad2ad963e616e8f4eb1ef502c45887e7271211cc39685f50a4d55b61a897e32ada2b12c72c46731c961fe27186db264d583e23c84fd09c2138c34086db2b874c9c25452b189fa15aa63bc6c30d4663aa33fc18d0aa10bfe1a882ff0d4e4ac217fc35106de0ba4361960f10861f2c33f84710d6e4ac419197ef05fe0bf437485bd023e086427584a709521c6c298839f30fe63c4174836f0bd6583463b8ab102ea1f84ab64c7784f25f8c110945f0fca31dc56a85f51016570a958c6c305d20dbcc7a8ab302ea4ac2c7ad8f52fc560ae0ba982ab1eb502c45892d8b1e71d2494e58f18c5e21b2c1cc175307163beba98f4eaadb0dbcab658ed8c821cb2c70c64331c163ae174836f10b963a61aa8c5c8b6b1b6c32785b4b1cf01fc03e832cb1cb18c49eb58e3832a3d32c70c6411905637e23386668b6f191c2db4509aa3e16da282c5370a1215b42829418b1bb175436d8647079616cabf9c2dd2fe563161b798c52cf62bbac6dc6190591573619195ccb1b305c4888556d82ea55b2c6bc6470db6173c2d958d5a68e4d7242ec5eb2a5217dc42e482b86b620aac4dc6473135634e3e582fcb1a318fc9a158af86ee15ccc5758cf84d64c52c66d8bd08dd632e0b28204b193012402381d6abd357a444e58c786f257aac62c3592fc5630e13c945eb18308c43f19437062562fe2de886cb17b01fc06494eab17718b4436486f8c7a21ba94dd2ad279a4a6c19a58b990da62de161826329d562d61b09528911b09d444658b382b604eac4dc62d313562c61ff846eb15f08c411b56ebadd60cf2a7dc89d112e21fc9de94faa9cf04bc0b893e529ce148ac56c2793063101cc1847bb8f760ad2c1ac26304854d8e1b682e902ee60d296bd2f125ae4d8ac55c6250eb162a60528186b0eb1cac45598751151629ea239430b14b0b3c18e838ca8a7514c18158a386aa0d645f8580388b2600a9ebc2dd27ad628617386bd2c1b0dcc321827b2c19627e052817eb13b4b74426589b8b9e1982c4cc645080e21aac25c40b3095625e16e82c2b12b18a432197a2b12718b496558918c525e8ac47c0e329b16236320872ab11716fc2d158418ae66102c44c3732bd5621e4509588a96752cc389588584f60ceab90c25f2e416056c0a98590111620e07780ceb103488491386e323e161fe35a8594b0fb5f7cc3dd8250cc961e636c869ea803))) (q (ReplayFast.packedGroup 6 0x3fda19ed5f30719061623998f718ee0cf44548184aa7b11ccc164d97a73a4da42d14d1f86d24db25e0c6c70e592cce365934888471b34c60409b8136347c2118d97166605d435b8bc1271218bccc3871ca50705d4aa94c37912e1c52211cc3708462cca429c8530675108e04d8d1f02ea18a41ad827908464a0a2f6c6790cda19cc33d85ec8847502c45187148837108c2f7841aa51715dc2ba85e89b33189cc234d93b2f2225a6c7ce752b8122964528d8f0ce2582a6c7c72d0cd622925e0cb330136347c61b83591b1e1f9c04d8bc11a3d363e04d82e91a3d3366364968899270d6c31482790fce22840ba87110ce20cea5e0cc3702ea553a52fc57104f262aa52ec6710e210c6e1b5945904624a2c157409b94ba33645e0831b278a324c6c982312cae091404d8c3714be469a6bdc26f0659297652e8d8f17820c6cb2b809b186e0d241a586910c225b4c66c822122ea297e1af8b3294bb2f0418d93c514be2974b2b834906961a2434882ed0c12184414391cd2d9a0e54015428585d60a141a7431b99b20d9c6cb8c37256a225c93e889d286e227ca0386ab1782026ca9e86910d760d3c1408c932bd6366436c86d71af6364c17282310c7e4e6cac884b5063554f666c83671b2e30dc95a889724fa54f464993a512a63662a9eccd906ce365c61b92b5112e49f45e0809b2bc64ee46cc4d47a17206bc7f94bc19a8e36640b68c37282e365c5998cd9256a227c44b93bd282e365c61b8629331a2f04c3799890a4d351e04d93b911524de40b693670a4a365c2048d4706ce1c8a9a4c63d2691026e66c809b178254f41bd8d98ad5b11cc43f553d8136254c6b3d3b30db214fa04dc09b1b2e1aaccc582e32d5a36646b3953d256a30daa9ecc371b2e18a444f889d112e61bcac893bd1b2654f49f88d7aad5b026c6b386410d92365c3558c3706c25ab2cc5c09b1b2e30dc95a8897277a227c314999330de36641bc8c932bb205b4cc5586f88e635ec33c985b192661bc6b3599385ca026c6cb8c37256a227435595911b26664c36486cf1b3254f46bd5993986e664695a86ab1ea70b94a7d409ba82e366404d83791925026ea0b8d9906ce5b4461b8a5f14ba53849e28cd90d120bb41bd8bc102fa2ccc015835f0e46351c04d80ad1ea618cc1d891cc9ea7336461b8d8f045608847a9598f8c4e542acc6c17133171494cc4c40b1acd026604c802aaa97552c29259878a4a10242988d46a5b719f433a837325b64fd2ad9c3750e594fa610c811f06054f8632493e0a5d316fc442479b82ee500c33e852288bb05dc20599590fca20f497495b283d715c431193e926dd06f61b88177081606f40f587e5107a661a0f5c1eb017e1914205837104f61ef440a997305620ad4ab7824b08ba5bda0dec177081606f43cd9379255a661e293867d27e9540e36083bf0c7a540aa06c6c12819661632396ccb3070fd41e859738ae265cacc0c16f0675160e310858326b965fe32f866101fe11ba802d1db0b0245b27e4cfc90aba4012bd5c1c52f5565f617f8d16b2f7227c44e94071086622c18394f0aa0716fca815979a4fa4e92cbbc62932ed54a61bc9528b2ef0de41b29528b2eb0a7c07182989d1b3a342315533a77a54cacb9c62526556356c6a9390b2e319043218c62b2cb4f349ae59618d8e2ca2c75c35b31d565761b78c6cb2b709d4943595984f6612ac19c80b0f295f963a48550aecb4e24457959e89730ba409786cf0971572e3659832a8231b24c755275a77a4b7493a53db8cb218729c7c63130d934be32582dd0cc534b6bf292f09a3b14e439c4cf98a221acc37f4c078d62301a656c5dd0ccd301e32486d10b252e4e0d9900a95fb0fcc1e947fd995a33e46978d1d0ffa2e4c57e8183180e07a40b880ad21ce57d479f4d2ba6b2572c39793890cea5282683c275271d164e31685dd2ec651ac2c9865f28221bf2656ccad1a561ff45c98afd02e2341c9c488a132b652a46964cad995a1ff45c98afd02e252ac6969589112e4ef4683cd070a4934be9ed8d2eab4f119c22053dba7b634b43fe8b930a562bf467c81710c4e1024292938911421c541b28c06aa830ffcbb254d1830665629edc52d1a5f1ff45c98afd18d7060cc6c47fd8ffa31aa689c40926f531ae6358d2527b634723fec7fd1a0f102c68347fd9a4a34743fe8d130a7234bca688d06a66b18ac05693349a4b341c3fe8d131a4a116ca5193bd108a15349c488af291e34bc2778dcd1a55349667c94a918d734b4aa08d1d0ffa344ccae84ef1a5634b4cb08d2f0ffa344c3638c6b1a4a4d7444b927d291e341a635c5dd2ce218b467c886d0c4e31ac65683790d56569acaecd2d2a823474cb08d2f0ffa344c36399650a9a65c444b935d1a4a6574683845b2ce233e2cb8d9611a5e1ff4689996f8d8e4ef493e996d8e5617d49f75965908a54dc93e86a30d521cac6958d250c72190cbb182dd18d5658669699611b9a34ac351870f112e4ef468387fd27e2344aaa0d9651a5e14e4aa095a11a5555063fe8d130d465504a5a8cf8aa83659469785392a8165ae324874ab2cb341c3fe8d1332bf102ca68c64126f51ff668387fd1a3a1cd4697995f1a4a1ae4cb28d2d271633e429594d0b2d31b54283946ab2cf1af4395595fb2be65963fe96871a39657e69686210e6a34bc9c08d068ffb1cd43fe8d2ea7a3) (q (ReplayFast.packedGroup 6 0x34cac6bcb4b06ae2c0a70ece131c4a167c70e58d58c1666ea983c2451d15367ecda8ac6950f367c30586030cc209ac5438169065a1a6c9838615068e0b3c34286032546367c18e860b0aea197c170806b07fa506453d8a9512ca669cc6a54258c161982983cd9f2849355674598d71d9d2a1e34d8d9f284a1854301860b0cc20d1c32f80ff05be1a1438f886d0d1a1bec34c85750aee67242549307150e119478199952fba355405699b51b752a1e7689315009a2a1ace4cd9f0c06182c32f866101fe0b7c4368ed10d3215dc2bc868507ee5b5c253931507a22a1ace3c5372b2d6716ce28e4cadaf15d42bc96d6b38b39042cf8e56b387670c78157af8c421aa4bd7935c9da315dc2bd96da9cd33b442c08e68b3873a2c2cf8edcb38366f4aec59bf9e063b4c2c08e72b37b05ec0be9364adfb538c29596fcae0f3824b838e3caff35fe46594a878aee012454389972de608c45298e851c2612cc74059bb8c2a0b126cfcd9f0aee15ec13782410c161854cdbc2dd0589635e1528e9e9b3f5ba46cf96e90aee15ec13782410aea3a2c7398231336e32626cfc5750aee367c67498d7188d66e6137868d0d0a3b7ccd159b798be08845f3544bb36a512c62659b5b36a34cc1b28b02b36b0d6c1ac8b4ab13b5704c4e967ab1ab272cc6a89f4b36703dccd8d759016966be20099aaa8cf519c6f6c197031a37b2cd6c26f307966ae136928ab32b15d42bb9995188535562ba85771aaa3542733ce6b1b66105c73359a98c2615d430185792e2a11241dd54258c16180ca1259a786c20d6c65959a5ad6a0eeacd1c60b0c06199275bcdbb1d6e105c75d59a1854e39026e9ce0d1ba606bc716599f84c608faa33d4671bdd4cc69989688a60f182c34c86030d0a61f421b9306b33715dc2bd999ab33b0e7c254599b85be0b7411f59998d1a1a1437f4ea99cf2167c754599788660eea73fce5d0b0239fa6aacd551aad665662585bf188d664e29583bab31b0b9c1ab82fcb31739cc74f828f1b95660e7398eb305ee3822c8ac263272963ce2bb85793305604e2399812b1af088473958d585ce1ab413c822128621f3417e5647800e591a751c1131d455c16b828e88b07b0ffc94557dd96922cfc2df8b44aa3b18243088660aa0f03840a5819703dd50861fe9420a4c3554c4545257a31a47ac1478f9ca2bb446c7a6828f225145360e3926c9e7b455c933854b24c5349601c8037007640d47ae8197223527a6480835f1385278e1b083652dc5277606881d693b357a438849d18a021bea41bc5e50bce022225ac0ad1e79062625a8047009a06242f189d88dd74984804844f24ad12d625a89df0ac2062493645e3a4ca496c227900c896b15240c484b52a0e27d225ac18909d61bac4ee85e313a2013402490db24b612d4a5093bd108a278a2f1c5e3295227ba375c4eb0312178c4f78d250e0e006402380490dd664ec34384710d3260f446c883703c2243a375c189009a012c02484eb0d761b6c36a87fd13d24e4429888ab24ae46fc86b88430b3e0c2c3754d2593a2062427589e3229a27624f1d29d13b1178e4ec8d2513a215240c4804d009213ac205950713ea19049bd938126fa277431089e331ae1ff49c886c51156210c8ae943f0bc627a2a83c06f00e6568428e86d908f264ea8a6c40b009a0124423884526f249f4a4a93ef258a11c44ee89f50db213a2692c4eb13b2116c6929914831306244ec4d25a6f24f34a50866f29790626692914d0312277c275850113ba541ca52d4a50a99541e22d967113a152964239295a6f24fc28a6cd250312277c27589e9229a27bc351951d13a250fc2de92950dca22249e688d92d1224e294ac6bd0d7e27d486787fca29b01cc4ef806d00360064a8394a909262744237970b11b2061c22d91499f26442c0c8906e9a4b34948a489ee9a4b278c354804d009613ac94a89f51a4a45344f486bd32ca22ac42186e50b7a16fcbee87fca29b278c0259465229a1ff2692c18900e6278c4ef806f009614742a29465229a349294ac9e30c421aa494a8459294a1404b5489dca94b433c3fe86a90312277c27589e90d7e16fc3728891a94a224294ac9e309d645244f786a931aa27a4c79889d112e210c93e996513ea433c3fe86bf252965963209966b1e74d744f158d593c645244f7804b28ca1ff48a686a90312277c275951d13a24f842de996510b6221428089dca29b63544fa5149831245244fa8dcd219e01c403985e9295218bc324997ea29319040c489df09d645244f486bd29521cac4e898f3115d452639381891c15433e32686d7309106264ec8189121e14e429b89f532be27727e4c40b26f506262ad8555219e1574026801b0032011c27581a722923f240d481891f7145260d79149089e4532867c04d008e012486490cf089e3ec2cc4c5d330a161561b1958930aa0c0acadc62932b5661e01383ceb277012402684e8b1ef12cc86d5797809a5e5ac60c37b06f22dca19bc2e7066d38ae20593ef1c562ccac5ac15b2e65501645492ad04f20d4ca0258abacfe19e4c2542b385ca11ccc1b42ad856617dc1564e878af60914743431b8c7e0c6ac37c35b04f20dcc32188a4b05b64ec649528fa77a4a3ab69c3672e715b3631498b4ad1318a41b28710aafb0db4abe560b88164fc4a578456aaa74de42e4554f819a53fcac54c778356) (ReplayFast.packedGroup 6 0x38cc6e0961b034e1dba12eced30aee4c9c2ba8b190aea3b4cd0283fb007a1a342bb88e504ba17a4cdc92f91da60fec47285bd103666a4d05425d817a182c30a826d04c63a5474082c7054e2b3a093c761015d03167068ed31c0a0f1c0628ee90aea15e41fb83bb08261f14bce961b0ebe1d6c3bb87672c26097439e8deb1bea3a4c6fe8ea52c12049c7324deb8d1a182c1be8737150d1cf63e285750af20fdc1dd84132f3a1d6c3b396132c36069c07e96d70d1a182c6f5837d150e1cf42af94409bd709746f58ea51beb0e147494deb892e1f142ba857907ee0eec209979d2c36069c3af80d9005e0ef401e8deb28723b7a6f5c03f048e1fb4764425d8f8a15d42bc83f70776104cbce875b0ece584c151875f0eee586c0d38d4f01b200bc01f80bd0aee15ec1538deb2e0a08fc130825d048e3abc73887ed024e3bc424b8e069bd703f4b6b83bd0d321a141f082590e9e37ac08f84a70ace51026f5d997007a15dc2bd8e7d1bd60124a3c810b048a37d26f5cdeb092e3b7e1fb96f301fa5b5ca20855f2e7939f60a080fd2dae52146f584972882157cd044deb8aee15ec6fa8deb047e09840a38df69cef573c07e868d0d32125c26f855f33d136de0a19938818b031406c80dd1cee665c32e8db69cef15d42bc83fb077602f473b40c58aea15e41fd83bb082602f406281a72c361f1473bcdc3087a67e4472881b04da098c76f8e97054e3a0a3e2d9971b9503162bc857507f60eec05e8e771cfa03140468edf2dae03f43b7c4672881031605e8e7d1cee15d42bc83fb0776104c062876f0ed21f146a780b11dbe665c6db82d53376092c6da5441b3f2081276fc5750af20fec1dd860b0c2a370c21e88e533f22b3ca20881a9cfb0fec01e8ede9cef0fec01e82a3322a39dc74182a71dbe3a5a73bc65d2f920a8cc8a8e77055239f2be4c2a70556197474947ed87be5f221e3c5750af2393c1fb96d7332e0eec6d88413005e023406c80b12c361d7c3ad81a70ece031415183c7322a3904153865d1c850f1e3bb87ed007e395c1f099f71ca2125c6f7962b1c1e0f1c722814d04b61d4a1e3ced11cae0f841de99c5078e12bcb4c59f787c200fc34c868509d65f2c2538e451d5638fc12a97d92b2e383a702ce0d08b238147698e53077a15d42bc8b1933ee16f41fd97153417160c58f59f78aee2c6c3058603338a666c3314e059da667dc7024e998a6a14ec1024e059da638341de860b08b21a347028e99091e68240e385590e6e150ad04c68d0d32137cae7973d935e2c5274cc5750c16184c301857908920eec1fd865e9c0b184c05e84591da6239401e860328f2682470284492fa5381676980bd11ca00f4a3c9a090d1a1a64342869b0d2651f455c810301be00fc2478e051b8a3bbc0ac85750af6072cd0385592ac603ec1148e99051e39b2702c159157215d42bd8e050396681c2ac956301f608a4cc54e05957215d458c857b1c0a5cf4123821d045239bad04c3bd0d1a1a6424b810b09ca2c5424e8eed09663882d00c35b0e215f4e34c85750af21a141dd83f9094d5eb6264853ea883098c1634e0d9da65eb470694411ca615d42bc843d0776020405d54419b62519c24e8e529c1b5eb47699a011df212747698ef91c663834a20860b0d1a5f4c2ac99faafa738140c88dc6a88338cc247868d0d3215d42bc84df09ca072c2ac93bb07765f4c71cc68d1c6b182c39b4e338aee4c9a706ced31df25b5c71a848f1c7202f401e868d0d321a6c34985750af21a14719844f093a68241dd9a0b09ca51f4a208e0cb41714ac769860b091e00f43468699009251e4d0584df026a1cdcbe95a0b9c76072c29f5a099da600f434686990d361a4c342807301020214a3e8e3b340f1564bc85a058c16180c32f5a0384a6014acfcc5750af20214041807d02ce67e41dd5a019da667de07a99f71df167fe2598e28b3fb1a3430599fb8e6e14f298cc0f5007a182c30183fb334a3b7c0af9319040967e634c86850766129c0af975b025567de21e80bab3eb182c30199ab0cc9665e2ba857907ee665abd6d7ad1dfd67ae772844f1db1160e3548582ab9f0564ae740998092044c04c57adb3d63b4c34c86852f5a5b5c2538e5333e7156c0e380fd33e3059c10257adb3d63b4c2bb8e5b264e071cbd699ed838e1a3434c85750af21a14cf683bb33e2139425385590a7d67c63098603091e15740b3844933df03d41024edf81f61a34342826d33563b7c0378205070a33e2cf6c6990d0a020404283f92fa2129acd2c6990aea15e434283fb334967ae769849d1df167a60e18204b3cf1a3434c8049009a1392cf2c3813331678e15487c0b3c31a3434c85430a7a677e0ea84e4b3bb03e421b80bab397011cce559db81de081204cc57b0af200dc04c59d984be0aec9ca59d7811e038c05759d5851e2acace9c7a30eea049ace7d7d90ed560f613786f93079670604b9490b377182c301999b338166dece781a903563742983c60b0c2a3b3e023804b05992a1e5438eb31d9e0c1c2bb857b260e66ec78199a78c161854cd399b6b3a30c4470b5959b2b2227ace0d9a70cc1508ece0804b0c161854a1199c18d366702ce7ce0f036a3752ce6cb0302e22e62ce5c0390af615e404f810d005567260bb8175155d66ee30198beb36b062c4ec59a78aee15ecccac2630481635ec6b836306aa))))) (q (q (q (ReplayFast.packedGroup 6 0xe46df8e651d5226b41c18df09b7f3a241858eae9b7319742ba857733360e146dc8099007600e453489b527ce018c1cf85811cfe403c1858e108133059c1fe80989b7337446eb830b1bb501866d48e5a80bb372c6d4805d00c2159c2b08e5280c30394774405d9b960394346869900ba139472f8ee880bb372c6d48db91b7e018402e8e0f0aca3882030ce510aca3bb202ec54901c603646d4805d00c2018c6e28dd51c86393432e99d9072612ccce283c50ff620b427a4dc58aca3be26dfcdcb01ca36a47278ee30ab23b926dcc5770af20f5a6dac3f12de536ce0af82049b5b057cb974da980c2035c03180e101b6380c72a970d1b521974cec8dc91b6a397c6e083930b3e36fc6d68e6f1b5e04240d48db31b720f14b2096fa9b73397c6e08063073e184c2598dc71b8a156c1fe84932e4d36ce72a80e11b7e36b4030970d01b636a470199d91b6a19746e48e5f1b82167c7378daf035236cc0318393008e035c6d58e69096637141fe941f061636e2737d7cf1b8d39a6bc288749b7f038472a8e032e1a19746e480db1b5267646da8e5f1b82167c6d980471d4636fa6d9c0630aea15dc01d8a690b0236ca6dfc0e11caa36bc70196091caa038470180db1b5267646da8db300c65c3432e8dc90b02397c6e0859f0aea15dc6df81ad178e07546e34e5581b639546f34e6580c60e7c734859f1cfd061636482e90309397e2bb85792c753956ce08e029c1b0e4c1e04e0381ce3a7a031ced300c6123c77c4e019a9e1dd472a4dc381ce07d2445c0e11062576c712475b87ba4faa2c1c3e127d5018e0318ed30aea15e477c96d71c1a0fec1dd849d082610f4700826d0b06370c4458e03032e37122c1ced31df25b5c70683fb0aea018c0f196df0af25c543ad85bd0b0538067698ef92dae668a2c1cb2f0b062cd26e1cdc3032e380272bc1a7284d3956b2380b09c77069cb4c4e3381e25f32712c18d2ecd387e0c58e15820e5c6a706ced31df25b5cd024e0784de3382445d28b0dbe222a702c1ab2e8537f60d480c49beb054c0a28e1e9bdf01140218e809bd7054475649b1848e4e54833496b9de25c7476d49319cf2674475247df85fe2bda062c1091125018e03180c51cb51cf61379314818b3b4c3ef873d1bce031477f492b8e6e15023efcef90f8b156477f475b8aea15e41fd99928e7b125c24797d30eb61cf42b38de32882073477b475b8c26180cb65425d8af615e4023809704b91cf624784972fa600f430986030af615e42248de7008e025cb08825d80561a6434d81c9038a0472062c1cd01de1a342bb932701a64bb4cf04099808e5062031ced31c1a031412e85771da64c9c346860b0c261a642ba86030af2018ccf58099092e057c24e873d0776112407a875b2f221394cfd475b8e7a026424e84970aee4c9ccf586030c2615d42bc83bb0892182c32f81ff26311cf61fd9a04813315dc99399eb0d321a1404c84a70ab21cf471c85428e7b15dc99399eb017a00f434686990d361a4c34281cb038e1f1439e875b00de51f23e2c68d0d321a6c349868500da03d4a3e475b8c2a1a6c2bb932733d6071c1a780990d321a340e584e5017a00f434986850e7a51f4039807111f2236498388e92dc20efc1b58ec68e7b0264cd29a04813315dc993809933d51c96773844f1db502662ae848f0c26180c2ba857907f20eec224809901ea059c346860b0c2a1a6c4a999fd069e2a1c28081892f490f1e17f8ade8313236417f88fe813315dc993809933d9018e76980630d325b5c34284a7078e0fdc07e85670aea15e41dd999703121d6a114c1432c2d062603886990d0a129c2b3868d0c16254c9838a870fbe06241c1993525165ba428099fd1b8e3a74737873d051e24aa0c4d30700e2185434d85750c0615ec3428725068e06241148e5f0f891f7e3058603307a0e1433047c592d624c44e289b10c4a0d6c3ef47779cbe234a3adc6990d0a129c0b380bd007a1a3434d8693011251f412394192882069c0e3873d1b8e3a7404687c0878f0fdc07e856702ce665cb6b99e9009215d42bc83bb082602f401e9479078e371cbce875b0ece1e243bb813528811dde06c808d078e02f402494790206059c28e95a1150e04f40d399531c763b341b981788e7b02f430586150aee0b2474e82a71d0d0f1e0e597ac80c73b4cccb8577264e02f401e815f00c601240858e7728f1018e76984970aea15e41fb83bb0826665c2bb93270d1a1a6427280630ebe5e741e38dc680c73b4c24b8577264e0fdcccb803d0e7a018a3b7d9c31489018e76c8dc700c63bba39ec4970aee4c9c34c868d09ca0f1e2af89530a79018e06c802f2866057c07e803f017a182c30a83df00c65f643f68e171d564c347088e1304120f1c32e826f058e3854044828f054e24aa1e3ce130f563894b2882a7055637d2031c15f01fa15d42bd82470112012c031822920cd018e031824707be15d42bb85e90dbe67fc27b425d8aee4c9c01e868d0d3215d42bc8e4d089e393c72a83f72dae665c1dd8db1082600bc06c979d0ebe1ddca19825d092e39441ef83c71c1e139425997d902922c9c12384f70b8a1b7c9458e56878f02f4024810b28f20744acb425d8d1a182c34c86851bde129cb15855b1c1e1324cfd40c59c1a3b4c062825d1c66393212eced30aea15e412e83f72dae03f4ccb83bb0826) (ReplayFast.packedGroup 6 0xec03c832d1ca63d42048c8230d721ebc3b48419006e00ec0488369111e02644f08ea91335223e48287af08324e2cc1688e28123208c344809100ee01e4743832d31f1208e3b48ed91346270c353876913463b644e18091104629342398905111e1af403b80791ca60cb4bf782e511123ac443e49a3911e3b6420c8ec91209223e048882308323b644478905271654ec50a488f8b7a024441187af0ed2106452682dd08e6199c22c93351201208e01c803d08f213f425447af920a1da44ad8419271625023b4d68701211d063548ecc8833024420c87411415106604884190e8229445004419812210643a0c52b28d110663528571120a1af420c84eb09fa1d0444b96871276283c312870e8e8327f4482927d104611cc9f2872f061e1eba20cc039007a12942968a0f0c424e044fc40919d363abc04884190b7a24ec3a08a0f327e08844cf47419d3602447578419127616f44ff8ed90d4a241435e8039007a1adc3a084a909d61b944478e752b82267a3a0c6bd08e211e4a9989fd110e503220cce9b01223b64757899f31e2283c17283230d4a634c49d43a186460b9417e4277844264fa048ceaf0c463b6435289050d7a15c474d8011002e1024048827709d6104450c864132ca4e2c45688ab14c2192c317885110861c1c13986e50c3a16fc2bb8a5884ef241450c8039007a1024320938b26f629847728a388123102475786231db215c448282a3005a268c73b84eb09de13c42798ee70c82116ccb288ad115222bc405881510a24de43a492d50832114c22a809129421494968818d01c20e8402297c308ee1dac3b487410ea6353c13b931c9dcf00e401e8a2d142a3b9635b8eea9cef004474d8017082224147578ed9134600dc0098edf145a25044718ee5030e02b473b89d49dcb18bc01d803d00f201ecc36928b337d3b7e94e92b932c9395635b89c29c9b3df42c08f8693473abcc00816d13463b6448282ff1c9a24d24d1ceaf120a60040b68ed92a7219f49c589a305fe27524d1ced92aea22743e5889f1cea3abc48282812bb20d2c34483511d92268c72a89bd937a4a7a726c70d1d360a041a786890a66393276cce9b14163abc47e8957015a00dc01d89bb1da708847ae4eaf9d5e3b365288a6c9d5f29447574ec98d7a00e401e86a32aea227444b8843277a1b9427584a908e25282757ce9b1402252c01b801300223abc53986b70e3e23cc1b380ad13c2061c73b4eafaaea225c93e890532ca287a74dceaf1d353b1e32096aa9d5f16f4318886c9cd339a49c04a29a9522a2c01d92b7145229b274dc905295200ec95b8e9b14da2a2c514d51714513a6e01d92b729523a6c7348eaf2702287a757c03b256e39a4351870f327e225c93e9965128208844d14e9b94e6256c5169965115a39d4ae089c29c9b01dc01c803d00f63b1a482ce9b120a1adc75749059d3624147268a131d923abe7578a909d9301dc01c803d00f65a1c2988ec7894a59ac2554e4d9d3625844828a8d00ee01e47638a9113920cb41918e4c9d8f3a6c757c9c91d3624145468a5114f21a944b082e50646634a528c03b007a1ae42cdc62d0b35241674d8eaf14263a6c01d92b714f215c401e80392e522944367847329562a4431089052b062722757ce9b007a00e4b948a5129464e24450883b0d9e11cc48289c905ca663c5488e1114f23ab62b894349d530884b344ea588e6531cab84ea392a63a5e03b8039007a01ec3408e969d373a6c751868f12a53a8e75192f300ee00e401e807b09525a9c28e4ea38d02254a74ec4732cfd3a6e01c803d25da52fc340868f1d133a242aa84a89d2f1a3c36c851d09511e6e9fd85fd0f353a5631394de9d2706d48454e89807200f4340868f09553a1e1408013002206041a74e818d1212a273fd0e11f86421273ec5230a4a11cc20489fc9cf302b473bc1751e7d39c67919027031a4072737c151208d27b64f08e1113d939a631086291295399635194809cab28a419189a29ca7270c1918a8a9c9b00dc01d8e1114f2241411080ad1ea121ae2b8886b0f6250c2710d5c106a6629a70ec0ad1209384635a95569c07012c023861b0c1e0b326f8c3ef2dd5378e14790949bc305ec17695d89bb700bc01f970085a70a9c1694dd987d653626ebc07f01065bd405a4dd181be5e6a6e4cf0503dd371e17f8b4681331a0404c89531605371699c87fc813302643598afe92634e0457a40998d722bec35b8b010c422b7c57a86412f460d8455a4061a496113c922405d80c20174b2f97df086e24c404c425d886e14ca04cce9b01ba378a030c05d00c2018c1cf86130c06110c3a28ee301be378a030cdc500c2017401b80d700c60e7c30586990c061a1425481670ac6081412e809905be197c20099b29b8b018402e80d72f025b3a04ccde11bb2037c74b405d9b96017404c893101c603646ec8da91c86035c6da815f040a073474e4db580c60e7c34c8685095124c66d4893133360e147078e410622392a498d99b126238a41858e8a9263666c49844e98d1a1a646da84e48133372c0728ee900ba372c07180d901ae0ff40308167013237640238e5f09d236e403c80112dde635406844e982ce1a3434c843909d236fe0e682049b73182c30188370cc102660308dcb01b2397c1c28db90cba666c70e8dbf013237946ef859f1bad36feccd85750076)) (q (ReplayFast.packedGroup 6 0xdc19689bb002e005411e89690026233499c96a7136a04ec118803b135a18b4c2c403b80f201ec2be85bf0bd242847e78309236900de149803a80230a4c0088037007737344e44037805a01ac3008293006e00eca448a9080770a4c1b0803a827309d431f8940806f00b40358601052600dc01dd48912c100de03c802d00d6180401e8617052601dc03a807b006e522453d40378076516a008c03b005a0a4c00b80770026005403c8011151a26ec4ab8a8b06c208f41968a5114da0884848813b0e6a04da008c07700f20044196892f005a270c03b807500f201ec4f18079002e005411e91f123560c1c90c40118b2e3a8c03c80770b2e0cb43248013002263143a5813903021da41918011002e01d40668039006e3dac82190ad1fd243d40da819111811da6016876913d2256a3b4c3610ed1165e1498961005a0a4c5488361002e265403b8075002a00ec03c807b047a0cb4191916f233608841188a7b0b2e2a12466c6810526254c4e4402d805a5a8a459d1cf1ed20a548b6431b84f60c6a3eac6ad2b6100b60168dcd0fa921ae17784830d3d00b61a887d5282e01dc03a80370026004403c807b2952061c01696e3133624bc73c899e805b004c3ea94170022061ca54802d10d61c3400b896f13da273c49a84092ff619144ea486b9c220b9c43588b3037a2802459c86b05ce00ec0ba81bd12760884875486b802e09ec13c8928837b05d4c9e833a805b1f54a5494172d0e384400b802d119a23cc45988fd11d6237446b85710d5a0b9c41188e70e6a06f447148238d8254020dec1bd11811f5614987d52952284a3eac2931392384453c8037007625841108e1d1eb91ece1188b3280c301847fe47238c4a21aa256c37304f612b22ccd03d1eca065c8914419832243ca20ac2f71ed90a4e2cc87230526270c20a822114a229ca20ac2930b32240403b8075007200dc01d90351eba34940c890eb23165f448c64293882a1c8c20c8599006e1ecc149828f1ef60d9c3ea822113da0dcc7c447d58832190cc61899a85271c8c20a87b3083209d401b803b1eba45e414983670faa266c1b991868fab00ec8bc83671c221064321882311e6235c3ea837305ce4ffc45e86af0d761f4a411c367006e00ec7ae8039206a004c0088191030e43aa3eac41911ae628447e47b3806e00eca454415882a0d44b518599082a27a4391441588321c8c13a8599082a1ecc4118a730b2e1f5453f48bd85ce58323eac59915161af44e186431ca60de417287d48f67166420a89c3117a10643918275007200dc016803b044250c43d987f9253e57041f388d122da40d47ae837f070645cc8c38d252236053412d837d3215234601d9178882b5a8c20c86430e4609d4708859906ce10544d689ed06e659ec17387e52c1a1ef435e86c5055e29b44fc8a68882b1064321872304ea0d9c01b803b007a18944b9895111a208844358f5d082a4622468c41904ea190c468899b129644ca4b9c017002a004439184190c8609d4317836705121c1c4b988d1259e266a4b9c625006e00ec01e822110d645b473984052d8e111a4a8c41904ea190c4cf89cf2862252e1b993ff0f611c8e2cc87232d46256a391c59912b618bc1a884190c8624bc1b3893506e609ec17392a52c1a1f9435e86c50f7a255ca3189508833005c4b48599131e38444c28419044224a220cc0170b32263c4948017006e00ec20c872312e659a44664419802e01dc03a8013002200ec03c807b06ce25bc20c96e092830d8431385710442252c94f92b5113e1ed44a0885092971fe444e92b48b3329442cc801712964e2c4bc494b93fa252c497876913fd27f650289fd1b264ad2502c07700ea01e403d89e313ff364ca394941882a0a7a2ccc5991282294473448a58c8e66223a0c35b1149166603c8017002a08f4386803b007a1664a32861700d618c44b9899f140228141bc8221046245822ccc017007600f43a08a0b13fe4ad4172832306c2227444b87cb108649f417e97ef274a08842de85991309282e5148a0a93ff18a400b807700ea01e403d89691376190c4f197a28e831a8c3a049fd94a226b22cbc62d007600f42cb490585ca3ab2447c6c931d51f1e93e87c68f5f4ad452b929e81231aa4a6a4017812200e401e80172e521ebc7088a3f295228042048e11012224149bd863b111e29a24fcc22f28c9208e01e88228f5f00f404880170f5e208e30b8a728f5f005c3d78091007a185c4a547af802e208c454890513f2190401e809100761ebc50f85d10b3127e69b089049047024401e93cd256a185c4d64717808236da00bc8230e2e005a4d1c6d3118f174c37d47178122241401c803d2e521c5c382852b0a5a1a3c9ae8a4d141e10249bd863b14fe174ca764017904600f404880392e52241400b8a3926ba2984a5489ff08124dec31d888f14b1005e00b88a9115e4de43a4935d118e0244a54803d00725ca44d188dd2946239a4d1c03d012200e4b948e7d02da1acc01b8175134612a4275854f13c306340c58f2a934711c434e94a12bb2273a463c03d012200e4b948a4d26f24fc4516488f8ba663c2411c89724fa005e00b87af920a1b2439593910c82288a00bc03d00f6005c04880392e52192c1e799888ed30d8c4634419830e05d487540918f5e208c0488e550d721da45398221083224040568077006e) (q (ReplayFast.packedGroup 6 0x116427581ff0add1f3eb438a890f9e2036405889f11f6663c4dc47cf8c4e3bc2186d68711ee188c1868a891dda21544068586861b23dc31b894f0619161e01780352bad0c363669687061a1ab44e0430d8a22188c01a80330b0e215c3e78955109a212c93e87030b7a26dc4c692f3151e18ec18685a292ab00cc018831d12aa270247bc6372d0e23dc4a78a0d31ca261a186c72d006600c4186830713821ab41804987931a261c5018a8f0d8a288448f8537149628ac52182312691290e9a788ab273d28864c6898714062a3c36295bb115a28ac205997312b1280e29a85391456292c48f89b38d9608c4ba84987930e568454749879176261c525850708ce3a224c3c98d06f208c45458a2a92ab0b94180494f806600d4bd748f7ad0e2a243108eed0ff222744aa968715124ad44dc46378c6e23da3e6c033006a1ab42c346378c6e253c1af89b28c6f00bc01886370be217bc3e687fd02ea068c3c793bd25ba4baa48cc67d06751f3631b894f123229f431292e714cd1e56338866f005e00c40ba81a32dda1e3a31bc7950cde00bc01a863714061024210951b100918de350891914fa18dc29887cd14ce1ab44d947cd805e00d401883b91f1641948e68021004a650c05a4795923229f40178033006a00c43e681a30f2a39d440585872bae299c501853107723e2c8329107261601f4a4647cd82da05d43fe891914fa00bc019803106ce0d241a582e31366253c13983030f9a0a7a48cc02f006600c4510894f0c5223dc1b28f050e22227c45087b50f2e0a7c13a89872d524e040d18a43150605c4c2d89189e0b1aac4d94a578c4251cc52b8eec9de300bc01a904e9ddf0cac3814eed806600d43548586807300e414f4ee7821206dc0bc4ee581c6092c83199d69b73090c122808700520f42409c6cb077e18f420584731026114a008c0111b713b6600894209dab0044a114ecd802266f2764c011337120de00888369d6b0044bcb4c078022301a2c9c0110b2519a600886689d630044ca04eaf8022640a282c0110a090f3600883cc9d530044a1d4ea3802250e274dc011283d3a5e00897b09d130044b614e8780224b8273ec0112d7d39e6008954488ff004423f42db80220b6a73bc01128f939a60088eb499c700446714873802221ca453c011114d398e00893f29cab0044a0c4e5380224dda712c011274d388600893649c3b00449864e1580224c0a015c0110055022600880889c231c2c0c14e0d8c8629a2700c231151537465ff8c2306ba2ae26dbcf7b051e45e2696c37932b93496053841098d71a64c7f8062940328044434a918c421a949ae997b27412a36384987895172ccc9b49936950b00441fe940e94ff52740dd81b3211929ee0d38c6a8f7718fc3dd4a798c7a604a3adc0450eb524ee0b3893a94e7038470047ed808a1fb2536c6a52a0529a63638d2c94c31aacc694a0f8d9e283a00ac36b0029296601f8dd094a309e47104a4d8c52680251fc1592f2128e60ac9a06946b190c96d4a2d8c8256ca514c63d2b95108e1b584228017050c005496f820e25ba511c3db1c1901e61f98078943f1b4468e4a1981b65f0a4d6c4791359285602090da94270714b644a0f88e6539a505c35924f12816356945494031a9cb3b41218d4e56fa058c0352e9900f6008840104da338a005c1050241000e20b80050ebe02c4001800b007927fe08692d28eb703a43ad49fd882e239a4fcc34906961a2430492a293db456491f81b3201927a61b2836115e1278e1ae94b293ab364ca5e49d1a1b2402c0d79156939f43640da900a939306ac7d849c382ee56e49fd44a788f2140425349bb8c964f5c16e860928dd0b4e12594e505a526d6340868709c926b602680490a021b54272499f82a60544374499ba196113c8684995836606c47d9498fa01a4eac86d498587f60ee42f44979a94652bc43d497382265a5ca7f496f83265c3a4b4c4c92ad125860ad8137027a136c08b40778c622294a328577071e5114b5e807732aa4c44b63495b8bae4cba4abc01125c92546a3b80d3019e11bc050864b2efd252e008954092774eec28e4935835204c2497c14d032e674c98f43c18eda1ffc061800b078124a61c983db074d240601780e50ea123f61f1803501d205443a748f388f21b5476a48eb877e581a345c5a10d16114a253c6b3094d239e0708e2491c70aa415391b091bb3f8c7ed82a51fe9235e36a86b313a123461a9827905ce08843568625113e227444b8e750f6a1f2c96e929f053265d414f998d06060cec1f382570322053470a469780221a5c9f993c28fab0b9419187d4919b41440cb8f7a9183008c01381868ed30f941d1406b831a01aa34ac1490261165e14082c48527004407f92e1283e1bf209cc62d0bba5f5a03dc01100921a5203cc4cd2c4e009c1e940778c62191c23285d50cbd01d6c12838a80d700bc0709756807b00d420b83e32a1100ee4db8e6328b100e63da8037913e1c52016c61b088d005e1b595b6802b1b34c064013acf6088496e87d280230044016806b0c62180401e861700260a4c00b807700ea005403c807b047a5194a4489951522258453d8a1302722a12008c01300220d4401c803d006e4ecc4a986810d1e3a2474b40378526005c4ca829312c209d40168a910c5200b41498a91146a4ad4c55889e802701e403b82931392) (ReplayFast.packedGroup 6 0x1024a51863b0cfa11d423b852518024a040b988d70daa16f43e9821b136e09f248cd2ad26f205d4bf685230bfa24624bec8a926f222aca1b88ad15662b0455a8ab70c760b9c20494a32502149455d8333117125de4549379158652a460b84092fda5a946044967936e2b024a6c46729ad2526457874925a1209e0fb81fb106d07064138c050382310c1b789490382310c4b38abe92932afcac68c40904f209cb528c40904f070462186c917e62afc1b193c7311a307a3dcd3b52185146610182010f7220dc28c85670cd11ee610182011cfa20dc23596c0863311b423589570e0619741c641c183821b6418c92ed17bd0706614831917be1ee4619991903811ee660f831917be4bcc61f84ef25da1b5c61e84730c7a25e41df8c131026209c22c85bd27c10c669d983190a7630a460f89770f3f08c47154319983e2d6c99c8c3d04620ddc15180bf236e0c647fd42ad846218fc1bb82ac86330354069802100fe08f2156c27b05d20ad4ade87b8838312bc60f8b5b12fa2f7c32280bf038214fcb0583bf2a7e30f20e0cb5b183e25f45ef80bf0c8a11cc2058949129a15244c1883d107621043de8815286e20943cf956f08ae0f741de83bf187a1b5c32685bb045e0ddc09786cf2ae2070415681bf063205540b880eb04ae510a4c1d3f1183d25f660f8b5b27e220ec41292f3187e1b04239812f097a0efc4bbd339187925b613d83730671259e0ba94a91826102429293890f9d257e2a890310e29256634f84a3073e018a4aac35f1819253e176817b0691251619186c30dd10eb61d68515095124fe4ab91628e9b1d3404f82cc9267189cb3c94a2925b192cc5e49278a0213f404d491daff20dbc1bc8c4e91f718bc324865e91ef0414b8748f1805e038c9f548e181de5f323f0c17505ce0d54bf687e1307d1b9607486e90dca267caa645f38bea17cca8c48db95f60d6c59e4765aed2105c3b248d5aa421f3a462c2591bb122fe0e59806917711cc75648b98d921b54280916308f2235c18e85bd062a04b474848b784ea1d6245ac3f12f712196262853c909705d4425485782ea4afa42ac6d30bb21142426cf85052a460a425c8af0fce4aa23dbc8af273a1f9cb50835106ce1ea43fe87b725511ea6b50862f0f512026c9999248f9f22bc9dc47cd95862bb4b3d8afe8f6f1ff40ba8aeb2cf62b023d4c6d30ba651141bf94968f2f05d44f147958e0e191c9d747938c5e199231bc6b7095116862d592fa883702b440587b52b8e106a2c3d4a302ea5fa228dc1fb03ee0222206c62b0f6a202c05692de873b10341ce441d8256009411242fb805238941ce403985f60d440198031007210744e089590a360b942c38a710f9a1ab4a29458792b222ec0178033180e17743168a8f10da263413a829f32f21ec228dc6250c5629c4b388a0c883b00cc0188a57083a18a4462892d0d560b94c2a441d883a00cc018851b0d561c4444e87cb05ca0c0a28dc8b7180e177431689c710da259c6c98714883b00bc0198031129223c44d592b50d56227c44e88a10f6a1f2c3cb829f0606068c13a898302da0b8caec43b582da0d3a01cc63705f60d4401c89eb12b23734547863b318500e601c88c5126622d401980352f5e25241da8c0712bd0ed61da863b28bd0ed601780310be209ec38a8927112e2284979927d0f2e257c9ce8333034500e601c85f704f209d44b692f313e21b149aa40398c5200bc019803885f70d9ca5586af0e0e0d4401a8063005e00cc01883b5139a23544cc89330812202431587cb2bae20149de93ef13b61b5423c91630d3e0c7417182fa876b00bc01a8031083a0ed44ce892d02ea18ac0d198332bad10760178033006a236c46284090c5609e414f87b708410ed60178031076a1e4c0ba81a2876b0b9c01980310f961e54181430d8bde148214dc6b30a2207f636886fe83f307e40fe808880b322149b4948e80af18dcb43830d0b0e015c53886b100b22a3c97986d1143e263448f85110df61bfc4e085bd063a0ddc14d40598b0e18dcb438057061a29c42ee9969149628ac40698bb1319015e2c3830d00ae0162180c885252a216a14dc2e52811016631b857300b2287ca7785bd0bba287448b98c5145228f202cc02f006600d453b88bf0bba18b4436805b12be28cc4c98a110c5209d420398990f62201414d98030839015e31b830d0b0e015c50e863b0d8a22e402c89f700b71ac42ee98df076a395428d8eee80b300bc01986270bba18b4436893f12ee0de413a872d115a1ed414f836511c1015e2c3830d0c6e015c02c89ab0d560b9402d8a3d08e6564443788ab326d016e31d86c5006600c48b188d7063a16f4180942d0b41016601a8063077a0efc51e85070daa1acc8b1847911ae23cc19584e50a6e04dcca89597004a1ea46f940578c6e161c3e79969101a161c31b83bf0c761b14a4788ad280e16842de830d0a92000402a805b00b200bc30b862d10da173495588651f1e1d9c07680570182400240fc6ab29a9015eacf83bf0c761b1402d8059115a22aca0388250b42173440f8833025e015c02d84fb097520361bc8e008f9f65a431d86c513521aac2ee862d128a21b431483612a5225f22c3c30d14d61f3c5239687151253245048627101a161a3e7c637061a29ac51386cb0c7a0efc3e78a090a5650fc2de84731452102c3458827123a)))) (q (q (ReplayFast.packedGroup 6 0x450482e8f85245248c417b8197082e2b8200ad96304360a642be848f0b820b7c11680150aaa0b4200ac62f32c652ac2e082e10f6e197c31c82990afa0b7c11687a910da5a84c128383059e086c01c94970daa3734247849304fa461c45d8983130e393400a81a70a8a0b4200ac197125e2bac00a8ac88f6f1584c9045c18f525a84317996304360a64a5580390cce5bfc1c640398afa123c24986df00720ca4ba9838106fe08b443686672aca5f7c2b0885b01ae03cc3db89391306261c2e089630b0247447be819733a9258e7c391d7051e258a4c3d1430b0244da4c1d05f0b02414a2e0c221043e010c0a589630b0247447be96f7032e170456049639f0e475c7fc81972f7d24e60219185223240cc8b4917b1fa20f9c12c814b054e536246ac197082a3d5242bd12b22320bdc814481b82ea23521dbd7592eb6061a190c81b00325dc2168d229247a16048c142b58c825ae214cc27d04365a84cb18351127204e42ee94cb04320b4415a827902ea215c3f287e70f6a4e24190842f195a0b3c14c83398bde1492190d6a10c5e658c49c85dd299609f417482b504360b446e68857281622c43f393890fc61f2c0ba813904320d44357968728ae123c1db997f0df61c0c31c85230d760c7433784730e5a0bf466a42b584fa0c8413d82d104365a841a88175056a0ce2190c93905a218bc2ee886d04fa086c5eb8337056b09f449c85dd1b9a18bc436821b281622c415a85f704f65ae45f342b58fca501c3de89390bba3734317886d04fa086cb5087a900720d444c18bfb188e258c5f386cd0c7e08c4211831b136e0ad49cd831f0642261a4c1d40b116218bc49c85dd10da086c3d48983273a2f824c1c98304f9261e06e83e105ad0b4649c85dd1b9a18bc436827d04365a841a887a905a22ac45638ac10fd25162168c62f1272177443696a104fa59d410d8351267a1b7c3d496a106a200e413e89390c5e17744368dcd0fca501c168940b1162086c4c3939d15ad261e36f87a92d420d4401c827d127218bc2ee886d1b9a1f94a0382d113071b24a0588b131110b465a2890715ba2bc4366863f0462108c18d82d1136e4e6c18f832107c257fa49cc9391306373459f49839b9a070413e821b10ae1f9c9c4893932c65a342988d5092731ea410d827d038224e442b87e72712260ca54968d1a95260e3f488568bff09e431585fe927309e459c8ae90ae618eca54967b16161f943159280917722ec2c0919e9177417c17b91fa90b7648433347b7a2c2447c8da91ad206e3f5412a858107ce052c01f95fe84fb09f42ee8dcd02725b54a6596a106ce1ea43fe821b2d0e235c955853d247a46cc2cf922c88eb20f4a51427dad420d9c3d487fd0ae609f46e684750f6e34a465994a911ae1b343568cff2a0234623dbc27d08ea5a841b387a90ffa18ec362862f10da086ca5488d7273a22ac45493790f6e33dc65188bb19e51ede204852108e630046888ca715ee5fec63244759b9a086cb5083670cfa52a423a840910b64e343db447585ca328a13ed6a106ce1ea43fe821b0b7a09f433e847525e6216ca54939d115a22a473a9379127214842048cf72b82328a49cd4a117f9216e1728cb288eb09f4b50836708ea0b945f4447584fa16f4b5083670f521ff42b982e5189e32ac31f89b704ea52a4312885b250e1024651427d8b7a5a841b387a90ffa086c1a886af08ea09f449c86ff063a260ca048c4f140a31a24c1d40917b124e63d4827d0b7a5a841b387fd04360d4436894a912724e744568e75280e168c4c189872b8226dc5ec49878462313a4c1c9b718d109f631793d705ba192c2f287a90e0e62dc02380f312ae0e3428c827d2f7125de1ef94d888eb5a841b385bd0f521ff410d850112ee4e744568e75280e11d44428c011a2257046534977ad420d9c37687a90ffa0d44a548953127315cc6068cb319fe1b3449c447597fe3294ae08d0484fb179432582dd27ae62dc2348047106e255ccd3838d03ee254210dcdcd2d420d9c3178475043621b413e8c0d0fa70dac5f3427d88ea086c46b96871b9a5a841b386af04fa021428a84510e061a3c29e838106fe199c1fb84a9261616bc0ed836f06f62d4223ac7d306de1f4cb5083670f521ff4362857329525a1c1a8862f06f225dc2de85dd08ea11cc4be8cf719461ab4ae082e5304d11d62ee85bd1b9a11d4632891d18d2458c172831d140925f6204863b26f525deb5083670f521ff4a5496870c5e235c4368c6718ca31844bc8c628fa752a46e696a106ce0d4431787a90fa633fc3fe8cb3081218ac2b986cd05ca24e446b886d1a3231c4a51827531a124e62de85dd1a522814356831d2a02458c68c493792ae0e323e9d4a92d0e5a841b383510c5e1ea413c8dcd05d20dac3e988d710da323c56e858718f51f4e1b582791b9a16f42ee8475123a2b7463d8c9904425704a2392a688eb179432582dd27ae5ee4c5b421ba95217942ee8dcd2d420d9c3d481c10ae209f44b28c4718322fec60682e70d5a0db4366836b2a022d845f3821b186109f613e96a106ce1ea41b7893908e60dec1bc8c0116a22f6410dd1630c960b7410d427d86de52a4b5083670f521ff45fe86c50c764dcca50421bb17a255a0b9c8a926f222b4a03927d038215c44bb86af2d421ea41a8803906ce52a44be8919126e2ff43fe8be92942) (q (ReplayFast.packedGroup 6 0x137a738c25f047939364a781c71c4b562c01548779b6e066c43b4e0b8db61392700d5a932cd37ce19182310071378e05695d694a30b9c1a98a51314a28126ecc193032a3c6a6dbcf451ce1364e83c90e1035e3eda53eca7d037206b40db8fa894fb39fc0d581a91f5900360068a7d03523eca006d0e514fa3f2a003d451000e00343b24d51a4c63e6c20b92509a973f9c22791de9a0b3c5c2278f8e99d33e94227906a99b3094c12b916c80070f8c00148b39166522c6db4cada09a405c185903a883310647b44cab89de529264ccb1b136e2b3a63dc5f330e931661d7802a988f04bc84d4c438c5209d420586451886214441e889f292a19bcad24c438cf219b4b4f4c418a66488a61fc13b03ad0bee17d802a987b0db41b58a9891b323641ad8902986711cca7493f094bb141c9c2433586b609e43148a5d0669270e36784732ae525264a499648b271ac42c948a78812270a18cc31908d611b4453895705be0e32614c16501fa252a34bc69b0d2d1d0613c8740983f4b7493e82e906de336260ec62930dd305613c835b28bd304eaca93a4980b11e427f84a897ff0434af64bf5808e3b625f9c147020a0bd40924be1841a0892062c3e901892f7e0a7815302aa40921e1c44f2f261dc41e14bd7806258a22c7c58f2f765d1a39ec04d07ea1cf25adc4332fbd2c2e07c83f72edd2afe0a9942a9517163c1134a898c9e6082541c54d0dca153a53ec1ab1d25085634f82150c391f8613c82e702ea0cec3f393890fc129de0ba833b26b64bc2508d01f21c2065c79c42ef80420bba189c313142129c6109824094d72c4c1b78af294cf1b4429f8738949704b44f281a9035e3ee2523c18b20e9290ece48b98947b436c18891c29467378c8544a278ae61914c56992a94435edc2544a1d8a96442a508c461181928360c8818d2051282e0fb816a9413038c07380dd1e9207347884a0382ee05c457c49f7a25e481c2a5920293e3163cb4049eb9e523dcc17b8f5a93c73e64887819120e1161e13c858693b7140423c86d50b5e5d3c4e6d8f309c9272e1cf967300c651724e3c7e7271255b2144c0ef01e20e3210ac21505120bbe00f82ee9383012c1318088937b41d40c59158937324644549390909705d41aa97eb109526ae116968106521c0a4d4c4732669267e107822a80270b9c1a98012933b046c34f952f030d26662de88d6932703c41c5484da0ba48547c2819d109924be0e2838a909b417490a9183109a24ba4c6d39920b9261eb1f926493070ba413c92ba92c70de4565493997f60dec5a7492f85f22aca496c2950b02070245dc2410599216e36a941a8fd33de4a4591ea8fb72d440b88ab48bff0d642ff47d38daa61ac37d47b78c12180476746af86f20dec5b1446186f22f62189c36f0fa50b4601a8033005e3d5a14cc2991a460dac64b429986de0de4633427d98e20dec5b2421b86de64a20b9c17525ad02ceb6a822d05b20b1201cc6c9062500563d496a106a2086c13e8299295600540598dcd02e60b4460a8c19273a1ea405994ab2d420d4410d827d053200540b982d1156e00e445441739b9a0d445f58cbb197e1fa4bf140b384fa118413c8173002a0a6410d96a106a21ea43578dcd01661bfc36a885b0f6e2bac3ed8cce90b709e45788cd50fb70ba42c340b39b9a11840b982990c465a1c2b8827d2d420d4431787a9063a02cc42d87db10da22ec2118c5e917709e421197e318a641643f2485b86a23374bf1863b0fca62b466140b384f20d4467497e3198e02cc3f247dbad420dfc195831d1b9a11840b9829904fa086c1a887a90f6e272c5788a0b084620dc5c5892d18bd1ede31d939d04f2188c2b89281115911860b9968704fa086cb5083510f522fd45f886cd08c20c741bf84231b9a2fb45eb8bfb080e116c32598f1316e02f4399446182e600543d48bf50d9a5a84559827d04360d4435786ff0da22fec31d872d082b24644544337877e30720b9d6a106a2086c13e8299002a0b44311857d0f521b7c19b8ac10d9a373455c8ac702e663b219bc21b04fa102419b81752aed0b46173989d2cf616f43f287e30e0639d43e5831d137902ce3128571080e60c4c21997319d24bcc62c4039a55a0cda00ac0152d4218bccb194ab06ce1abc38382d10706059cb7f86650c161edcca887070d5e1ea4b50862f32c60d9c10d827d053252ac00a82d10706158c0b395f52dfe199430587b7040a035c07780b30afa5a042f285bd0072123c24986df0306118420a918323f2417491487db2461118628083d48167199430593d71b9a1bb42be96810bce16f401c848f09261b7c2a2975503061314121841508c2216c05991f3235a0c2c85d40b381661f6c435d1af061642f242dd0391e4a40f41478bec816747147b6828f01651f6e1f18253029a0c9c3ed979b14b258c40228fae88c345848b8830b21251056c4e841522f645fc7aa917d2ee63f4220ad19f08c21054792446181660bdc81c905708c23e7a059d1f523ee42bc87b8feb089e105c0da80b28f6f1bb4413801d003621aa168c0150dda17943d496a10c5e658c10d8299295600e4357838d05ba0b8416887b7303261c48718e548f6f658c6e685551c1517060ae81d685a3658c6e682d10aaa150a168d4ab2d421ea4317996304360a6401c838d304a005432e857d2d02123c249918323f2) (ReplayFast.packedGroup 6 0x476c8168faca30b42ac8bfc30923b10f0e1ee83c2a2fb41847c481912209106620c9040a2f745ec8be81b703723ed28becfbd037641fa8bdcffb218606d488243cd879a5cd28b8cb21163a0bfc57a4a47948e444a8b7c39307b60f128b4c1971ee9416682c9040a2cf32b40c5907f21f60c2c8775151acbe52340f0514390ea0f043c24fff809e1d4c97a87430ed61fec0618a231ffd41a63d195069f1b3e340cb9068a26f05140f7512b821237240984935821224d2892d59730c9448e8c682f720e9446e08995eca23348ec86c81bb2015442e5558aaf05fe2a72001c0e50005415e0bd90569a3b14e468e4e6f829639ba504c0eb1411441e1b5821a93070db44c143ad88f60eb287bc10f29c524d60a2893494e7065c53950f58d965d427aac14b1ea9163e134858e8f2b15dc3ca4973839e25ca169c04305a50a4e1fe8292a1d31aaccda468b8c7a1a2a462c0eb1189276635589d89d2f1c2c74b50e39e7e0a3c87550e186fa0dd413e50d18a8649b2865d09b030542f6c73948ca177077cc0c8113005542c6a5480baa15f2b0c17f8ab4a15b075c26481dca14347648558309239536e62d68db8a13b131c26781dea1371c2cad650958e160d04766869ea12721d43bf87a11ed942461538f5e9e8303947a04d2da1b64834184923e993f34b464f836b1a61327e6968c9e8313062448450878c02182416250839f32443c0c691549fd3550c1a74f4baf8e3d2a7dcc369050a3fa27d1c94f02553c567d18f1503223ee283dc021016941c6aa1834aa0df527c8ac461ba2ae3e6c0c691108897112c30d82171ca540b606f80eb1fcd1ce68378738919b233489a49e1a8c2278481690229a3b3474837d2850d225722798cf31032e405a7b2c253049a459a788cf651e213cae0cd81991e55003600691129bef37dc0c6818b1e4141ae888907303223e6a832c0150a65418e1358db69a8f351c89a4be197c2187282fd0ab03624762786c0e501d6037c7865059832e3da282bc17d20a70bac015504faf8e0e327bfcf7f2275410e8a88f93032e41ba81ed12f211a0c2c8904fc3a6723f0a81bc18b033243fa819c143029a42d27d4cb89169e0d6c5bc4ed99f5247b266cccd91db139de342869b0d3239da6e9d9b71ba53756cd08dd49ecb039c7b250318322064c7bd502d832e3cfa7d4d1990b3e477a7bccfa91ef1409e8db91a50612428a810d0c321460c1c85a49cf939e444280fd1572446063c888501da03a439c84681b72289407680e9105036241fa80ec1ad2a254066039806f0a39405628e81690719404e0d58ffaa01f095c9f65005a00a47b2793c34f06d13796134952494974544837818b2215279680791289393379452589c913c937666ec915691c741cc8ab818b2221176e2ed808891bb238c46e8f2723a5403e820818b21e5125624a84910906123c778869e892b31ac24a4ffdaa8610b27bfcf7f032e415a016c60900593fe620780a89f5b05340584e239c46033a7b5c6030c26110a62cce5318b20bea712d6d1129e3892799c28700553c9e155919291b323644654dff80823daa6f2ca4b20f537668749021031a3c9a6dbc16906591c963928de490ef21dc6db8dd91e6640626fbcf35032e406a6f6c0872c7936be0318dff1bee05440584daba8ce36c46f68dab031636ba7bbcae7166a0d5c57c4c91968e2bfc1ab8aec91c7238c46e4c7f98fe321c4098c909e973ddc7a5902c9eef3ddc0cd81991e4d3d2ec178f4a9f3f3eb47cf43d587e60f5224ac49508813f5e0c58fd682c7058c8ad4ff5814603527f5d75f03bd0836106822a9c4700840508e229fd30bb40154fe1a15a47bc188919a9fb72d441ab8b5e9faf3db499188309fab0574baf4e1f8296387a7e8c045008600fc7eb4faf84c229c27b5c0451ed53e7e7cf9011028e409278ec031006600bc78e4c6b8d0a31aa435cfaf10d647da7d7cfaf21620c1c84e4faf86120c448d04a7d94fa3eba7e7c3d11f8b15e4a2e4fab80823eaa7d4c0e71f513f0e32894ea9ef33de47d44fad82963eb27bcc0eb1ef13f0604f97889f7f267c115857b0d3d3eae021803f1f553ec6025825f011129fe53f8ffb228a06bc8614e7d9cfa13927d3c27f044939be5ef8e6e9f3f05340a5814321053d267508e9f0d3d3d063bc87612eed27f68798f6913fa476a6c9c04b011129f653e8d93036606c47d34f119f3e3f0406c8f409e133c447a480e501be3c227a4cf4901b23f12788c0e101d2036c7884fafa1ce3f340da908c9f5b05440a290129f534494b008fe09f3f038406d8f0c9f1f100428e4f8b87f60e546f885d107a13e1e12b8f869eaf052c7ab4f87829a59541934f7d8506520c1634f7981ba3f127b9c04d07de02227b6c14b03dd3dae01f8fae9ecb03740718f088737547c1e7839b09553d6e0ad975e9eaf053c0a190869eab05140a990148b0701142c148fd8eea23f27a8c4d9027d3d1643682dd00a13ce60a5818b106206a4bba4f298a3a12bc791c8752bde58aa78dc0352a113c162598a448fd31fa4189476587c60e4c3b24ef18c06184c2234771889e5d0c3b88a229ddf010c01f8fbe9ddb3bb477782590496468a777ceed231e093c8e44eed849a096c12b91969db3469412591ca9d9f07bca1780c09d2758cc4944e89b04a02d431a97489b8f371c5804e7f9d6a1004a934e7d83a2))) (q (ReplayFast.packedGroup 6 0x647472a40f1928e0b5cc0c898103b607740ae813b01e2007c16d80d09303251c16b8fd505ba64ba16dc5170a2a0b6a4a3c2d7128e1be41c6494785ae251c0b4832913022fd4333498183ba3d6c0ef494785ae0e322dccfa5032e3c2a16bc16705ae16e4bae8f8f070a199a307c69d1cf116e60b381fb05ae0ca475a83850df21bc428a8e1d12ae16e40238a5b05863b648c4898085af059c4a3860f2eba03f41fe95a1232a48540b681c526320b5c72a8a3b14ca38344c042d7aeba573c98c95a1303a0ff407e975d08b2059c27596ff00ee2854a1083d5011220dc1238c7f238e47547fb90c123f248b491e8f8518ee0a9c0a383e1005e46cc16b96d53021471e8e38fb3055242a28e3d41b05520c248e3541b86123fb290ad6b71caa20dca8e95e1290d4656307975d002a251cad0919507060b7490a51958c1e5d748ca95cf038a251cad096ff0c6201dcb2491f7048a0a6480451958c1e5d741fe89472b4203f40b396b71caa20dcb7f99350c965132804d1f921820c2c8d949df85520aac8ca460f928e4ecc0fd894702ce183c4ef81c5263240247c785d3283620da804c1fb0c1e251c4ef817b02fa059c333860707060b7cb688eb5285a10e480c9008a85b059c0fd860f128e277c33382df1d6a071498c88a528365142804c3f905f5277e0b396b713be209c7c749df82ce199c303866907063894a1683488c1f277c21c894723de0e0c91296a326c9181e303860f0cbd349e3e0900893bf251ca2981c528aa209c0268a651436349c4ef5455802a199c7a283832429514e0fd894702ce5adc41b94518a2a19a2a26c299247d29a61bc8a68a88f1a44a4354458d7a4b3290ad36505324852a16c69d2229508602582c32835349e1b78d26a81f1a1c34786fc928f059c0e3940f285a5d741fe80151b9a0e1c16e865d1caa251ca438a6311de1a4435d836506925082a20d0c3287747f4a1cc30b236d50d635496aea85b503c0e38167285a3e3c29e95dd2ffa4f849b28c40a85f47c418490b8a85b373429e542b80a24f5aa11c1751a4550865328981259a277aa0fcffd0175503ea07853ca837296c51d8a65143620344c05419a9fa2704a43540f870637348f78438a40f0efc61950d5a1aa48dc1849206a8133d547ab902aa7ff093412b91989de3018c1cf8ef09cf339e41a740a9850e02a29f9c6850d361a644ac53e784ce08929e1d3c52a9d4eae9d59103036e3eca50eca1d21cd3e4e7a6854b1f25261e4c391588bc317842ef8088a75f023c0498f16857351dc32d865705714eae0dc9102a74f024c0dc99e29fb7181c30786629f533f6c7d451039fee440c0da90c0a21f443c86b81b724714e86b2b834b050e31629cdc3fb138131de07180dd1e1d1bd637a81ad18ed1bd688181b31f751bbe37a86ef0d3d02de05b802127bd3f368738fcd0372451296fc65725bd3f6e7ed835306c22e5a9ccc6432d554dce7fb90c1035e450266dccdb26e62cd29cacb35166e54ec5914cdb99b60d8c1b28bf0a71b4e3461c83591a4138361bc8e0c9eef3ddc9c6c35d06c632a20c2cd7d1a4205d40c2537fa4f2026a9bbc6c11afd4dce57383611579336e61c8b3506be336a9b2d37326ca0d84a26537399b632a41ad8bf0a6cb30e41a98d20a6a303e49a85361958613bc55d5351afbe550c213534fa4ce43642599258a5bf196c96f534996022bbc1a98ac4a67b455c0cd8f9a8333455c0cc9072a63b30f498e532f8fbe2ca298ecacb06f24c72991c35b15754c7e5a589e9158d09f6c6b8cb306ba33ba10dc21b04f94c761bb8aaea6330a04bd4519b8c52466a11dc23b058d2fa61b28be8a60f1a9c983531586b60d8456f52a996024aa45a3530d8d465712983c6bd26a21b9a981cadb31d231ba95dd2bb17a14be64218944a5eb1884b5552eb906e1bea972c46908ca0222970c085322d4b7e07c9828a5b74df4b5752d5954e2aac2df8aa8a1173f2c0dd908aa59f03ccc9052bf8c0e183c33252bb85fe2e5a95cc6150d363b341a7505da20641740c88f84a55f30ec6918d9b04f218a40ba86a305d2214a841ca470926420a880d1131f3a064483a505ba0b644040c88f82a5530bfc5a552a59a9202b461d52878db6661293ccb3722cb0bfc57c509184b2094412591649e17424415282a91e1542468488f0e9f4b3e94153903aa4a30bdc1478beaa49736546098c94a48b18d48e64f33823a0a14799834ea453182c30199f50cbd480e1ba967b255e57524a8c0f312a147ee6f89861264d47de32598b8a3eb366c66e8c3b0d464ad4a7c8944a3e7348c66e8c3b304636422d9c6470bae16ca8f7c40107fa199a76dc06307ce0f6c76d51d78646108a8d1c6312345474600d8019008e01240c08dab1ba6230a7ffc3db089e3ffa8e4c3751e6d4716a0597b2a36b40240d5910e89cf192427351b1888a197a8d7c39f0c2d46b694d88a8a347111433251a1a8e61884cac519fa6fa4dfc38942ad817e0ab28cec62904ea61a28cdc6210381363eafa8f9a8be317c4a8540138c4a004a468c89f11a2363a798cf31211945a68b4904c9a0b34148ac441185de10428cbc5330c35103e20780d0857f0afc99d5193861241328c7c4ff0a065d62523ca4728c1341683a81971f3933a667481971a09441e883837904f946368f59189a33a0a941548fde9f5b472c8f1904123be) (q (ReplayFast.packedGroup 6 0x1b0e2b891a0896f0da41c440f1861a2c8c0788b1708e6373404d9339166215cc3618ae6861b03c4186941701e212dc6878d031b9a4ce404d8ca90ffa11cc2b986c3824220ec9f844b781e20c3499c8dcd01361b0c31789530d02628ca0088530dc235e46ad85730c7a12da429c9530d1a1a049d986490e1221b49eb82dd07fe62f48fb887908de073430e842f071a09fc922974a8dc311cc0ba852310823524a05885918ad12dea548c270bfe34f2186c853061a365425b80f11afa35a49d9879f22c2325225bd38d061a34844298d9501e205d41748dcd013635f423986cb1ad2346c1df883d107617eca038825110a1b8425b430d99b603c486e8f770da2026c35188530e26225c9de93b3061a40f48b0d31903a6578a86ec0f11eee1b4404d86a30e26225c9de90dd0672343a86ed3bd06724fc46814f7792a603c25f8c6b93125214e99c80f0861b11cc1868bf0867305d419c8852998711cc86e9494987318d461c4bf188e614849f885f9229e330a429c711112e4ef40ba85250a4617f433e885281e303c4b528bf081e303c45f8801526fd35fea1f8b2e97e303c459a8b3716461b1c4778ae70d562fc46bf8cdb157a18a4a6a8b091d624e645694d9b8d221bfa6bfc0f1166a2b9c7bb8abd0c5203c459b8b230d561b1c7638b1697e303c459a8ae7164605b455e94c32569149e2fd852681e303c4b528bf11b3630ec3148cdd2a1635fc2398d9b19ba1aac3678f52a29f1b3cac150dda712621a841c6ab06c61c44ac188970bf260ea836c40b26864fc282cc2810c960b74a378eb0a04b0de411091609f4b1aac74a49f986ce27e26fbc5dd02724f9c3814d1b9afa54f46b44c039daa37849c796d11c06394a5f8c0f12d4a336c5f88d7d233e356a5f8c0f117e2300c140864b26320b74162965f0a7a5b5492b4c0398062fc261cc3b912d9300e66d996f112e204464a864326f6102c6b44bf19872309c3f18bf09423665437d496d8d72473222fc0df08be580a3f1c6ab2d5d04ee1df868a81e304ec0788d231a1e11cc35b862f28021c7c2988c0319520d4467a8a110c5602b499a8409107a116440587b527ae1084633839f0c8609d4bfd92a71a3608642cd40f1827603c46fb809b12da3e946bf942308e61f8c66e4fa59bee22627adc4730bf64bc253bc17514ee17dc96b4d4985ce1a9c2fd47e386aa0b9c35385fb305635242988c3b04f20cec3f187cb1d5a36441dc92b727d212927a3c1752a7937de00a813a99af4f7cb16493785ba2ccc442822f0b7a421c436442d8d1a4fca0c2c827126d04ee9c6813b1a4610b40c282dd0276348465486ab0c96348c68786c701e22174bb187fd1a3618ec97a41858276319c6918d0f0d8e348465482992bd622a49e69588827704ec0c28d9a986b192c16e9762827704ec1ae8c35255e026a63bc2192c5930d609d835d186a227c63b81390c2e59c410c839f1a92103461d4c77986a22746bf86cf05d236442b886a92d5930d6a398d912ce257446a44c13845e2cca216cf47013504ee216864b05ba04ecbb1889882770d7409d941091330bfc04d485d8ba61b4ca09483f823e068a216c35d0d920a64174960d10ba1aac62b43378d52226216bc5bd182506161b7818482771aac3548cd681e303c404d82d716461b0409d84eb26722cc49038b1685af04ec19b941705ad10ae6fb8c7685af03c419b86b7280214c4249842b05960b5c05d89e0885703c419b813b05ae592446086b7280214c431786490e12254c7d2868d05ba34940529876866f04ec07882d71eb60cdc32489531f4a1a4441f834e866f04ec078809b0c923d6c38482cb203237b416b84eb2766254c99c8fa50d761a34167883f05ba40f419b809d08560574b6c8f8f150a37649f0853288574e3416e81d72faa05d43188d2119ea1a8ca6a409d817602d49a8842d085618c404e8442866f4e3461a83371a413d6e0b6813b01e2026c2758f5b2766074c99c86c32632409481ed85f1afa321c6138d790d464674b445025866e35a49038d94866f11cc351852310764e2441288a1096e5a2419b4f5b827605b4078809b05ae13ac99c8fa50d860b3c16e938d186a343c6018d031a42319c3fe84730c52102c32282750ae6607a61acf5b186a321c18d8d789eb7365418d8c94986b11cc291883b2712209464984b7066f0cdc61a413b827603c47ad901581365a9493c4f5b827603c49ca809a82770b5c09d8f5a9fef52a4c124f5b9eb6597c29e81dc907f1824b8485c1107d3fae351969d2bbd25b635e9376907f40646f68f8f150a197a09dc83f2d4604ea41fc0f101360b5c09d86b7280218bcb52848f2c9247347d282dd053247cc078809b0d7a0b5c09d816d2d4a1adca0085311f4a0b741a8883f0c861cb44549379255a25b4508413b81e20b2ca4682d722ee61947d282dd091e14cc318853d027664bc222815d1f1e197a7d2d1ef20293d6e29e90828be717cc96b4f4785fe343ca9d8d209e8752344de40f19b9a03c2785c70b02c539e68289135031643fa706d167207931fe8c891289423343ca518cf4907f319c41f8c86847308e4b2c40f18a7a03c2506ca11141a3d1c0c58f24937b26f48894c77a04a3d0c0c890dc94773e448368197229d285682c91288333066491149818926488a4a3c49324d90b6e7f581dc827760641fe80ff05ba) (ReplayFast.packedGroup 6 0xf4a210c6a30d56334217dd3f707ad0486078996b02410b36c73838c8243016c07881211512166c6bb8d8d0c96102c2398a951bc20a04c7282dd263231346ac82c501965284056862b266a20f416684591016369433392bf0842596c2d6839f05f5340e4828da08b37048402d8a8901e2340c6178cd30c960a0476a98e505ba4c646a182c52cbe032c05696d51da6166c6c04d0388e6657c16e98e51996308c69c94a1266a20f422c8e7527ae199c31685bd2b8235aa612cd131a712a2609080f1151236346508d7727e220f42058473152a313413a99731b4230947a38d58984b18ac99a985708b26522544c12101e263845448d63191a30bc1bc8a4f0cea18ac7a38d428ceb09d42058c250cea19e494498ec984b102ca4a9873107a19cc9954a8981e20484c708fc91511303e316866495131b1c23998e119062a242909389115e4e8a544ca3108123d1c69c49a7849250a2090c05b134e03c460781211512335461892b5113e39d440598e505ba35140568d9908b24f5c333862d0b7a57046c14a89a7e24e244508d0f184a63945444c2597f643746764a89a56a663c60c412183fe33346b28d03184a1aac23992b5113a2a246ba86c1199a309495a889d0c5211cc17283230242420c8748e589513333436782e52b223ab46b88d6d272e2a2435885112005303e607995f233e378e1b1836517dd343e0ff8de2981f03c44d38c0f1982343c60d86ab256a22743e588432266358417287d52fde0c8c6ae85bd05fa0864be051339982306c95a889f101618a468786c905ca44cc6ae98e51a6a02b48d795d6a2674ad444e87cb0d5608843d78ead06060e7c238811f0e09303e60795f92b122fb2607c6c708e6225c9de94a331ca303a86ec6a32d1140f663e8c1b1a1e62546b04f5b8cda607a4d3c0f1134e3d6c66a8d65191e30c47bbc629256a09d444f8897251e612a7adcf5b18be33345fd840b27e218a441e938911423dda7adc3630d563d6c9f894d52712228495a8c1912ca3d1a7adca37184a3d1c95a8897277a528c69d4f538c860de4172959126ad269e07889a71ea631cc62a8c4317dd3d4e6608c7d0c86306c95a889724fa3d4c69a8f5b1ac20de46b44f5b80ee4e7c6af4f53a56a227c40582750c52102405697fb250236646ae857308b25a146af49a79eb6657c4d34461877e11824d3c6c7134e3d4c6298bed0c8665da7a9c9a70d8e11cc81e8f53256940f64a18f46934f1aac4d38f469eb7657c7ad4f77ad1219b49954f5b8d8e11cc60794a127122284457998f318e314a607ccb53322303a2cdc6b90c5a3d6c2cd444988ce18c42244f5b872e61b27a3c52b03fe119c4a695050a2619a472a98ee9bc70a0416e864b31f24c64a37832b01920c6441b8666859b18f41664d879022577cae88c169a6733bc1af8c4c9a53332c1af8c22987f02e405d965f003e01f461f4d1b99a60d7c6174d0f9ac60d9460d4d039aee27a46124c958c9e0b22649c6a319da1aac6d34c7386c6467a44dc40904ea4e0a3d8c27922661ec49de92dd1135149e20485ff06b2149a61bd86522ee186a609d92f07192fe6205840919e12f9e0ba8f5a94ef0b9c1aa8a7680b703c4b43805a97b319cc35e8d410bfe30b22fdc2e7038211cc7a386ad0bf52cce4fa8c748a4f19b42934a358d8234ec6818cbe93eb3254639427fa26a3dec0c690fe847709fc11d49719f36488c0ce907290b30d541ac8bf88f2f5b64b3086e18d1e12a2256cd1319f5016e078996b01e212b402d42cd877e15cc23994952c1641b441e80bd04e6501c60982cc8d87501461745fd877e4aca2f6c2ff1ac112b61b497f2855f1884bd1405b80b60abc6998d1708e61b1c63786e11a150abe02d82af194236346bb8f4702ea2104a058858855f05d41578d63191a102c51a84ad06b230ba157c6c7192a320c68792cc80b703c402d82af0bda34646868d3127e21a8c9c488a12d1230322f6c5ed1a0231946218c008bdb65c4a9d8fc91a11118659982ab2b5d0abe1ae82af02ea11846478d651b16191420586a30d86360c29394f70bda3512293c6790ce619ec29345ed8d46119cb428d870ae64dd43148c3088c311849f893891926346c62544619aea1a8c61b8a4d18490abe1ae919f055e358463e86a304f60dcc3cb42af86ba1b1ca9d92cd1901016e07885ed055e346468693f1107a4e24450805b06ca303202dc9f528e634a430b813900b630341cf8219081a33fa157c5ed32e20abc6808c6508161b241bc98ed30e622a433c995b18010abe2f686c7055e11cc9f89873107a4e2440588a106f217f463486a92d1211822fec9710c2e016c5ec839f18c218a46f142af8d8e65c4631847306f21cb445688a90f7a501c9bc94a30a4233c42fe846700ee1ff411889b7300a0aba2f6c35d2b1a2f9c6478d650c8a09ec0ff945906d61f942f6984d0a2225346a24be79eee0d740ba8f4725de4e24649945917cd3dde642847302ea21641ae87e728164e24451982b28e634ecb388d6c98e71b1c9668c729b2b65949a395de9ad31af4af54d5b811239544ad4d3d990a0bfc6404d1b86ba346c7a3431b863662942114d21a33e357a68dd3891142577a687c3591ba130de17486cf112e4ef444e8473307117ae60f85eb186d340e23981751a924fc264ad48f11524de47a34c57a52a22a2370c37930e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x308417383550b0d05ce13e80151a1e11cc1788ccd19921b1c2779533108a153422c96a5194a206c0b983730c72314c16e879285e3343c239827d0b361b0435384ef2d4a1b9ca9982f1108a221c5f3854d0a9e274c4eb86e5112265c468946e78d8211cc686880f06aa35222cdc0151aea5a9453b8d0885fb3664b9c80f084fb09f417e859b1982334c99c8ccf1b9a33444a986910dce32c4aef46e7913e225c9de85c9292a55b40b68a83194d166e17e827d0242166c665933919ce1b2c1df93f1186620f427584ef280e33ac35988850da254c22cdc2fd04fa04842cd933927e220f441d9389280e209442188a11b9a1b9c47586a326ba52dca068cbb2cde337a373cce5126e1ecc62d459b82420bf413e9339198e373466486a3296e32d42cd85eda81a399444485ef2e05166e2de85bf287e331217ec27d0bda24cc09082fd1b9a362435393391b0a1afc2cd87c91a2e0d5448c84231112323437394f10b7a62ec6c047c985ca361431e86a7196230bc402884f1a863604a1f92b70b7a08643e497ee85fb09f42f68933128a0d8c3559589113e227444b87cb10864ef42e494952ada05b433e9339134a254c3408691145e2a0c19197ef29e20bf42de8c771a212a0e31e867908160a141a782733082613431495fd18723042517c7fd2bc630ac6218c88934b345461695e31886322a4a2cdcd04f924ce6b186ab06c637346b095df113a1f2c421895326721a046af82e506465fbca7882fd0b7a31dc6ae45ed84fa17b449981211b9a4fc441e883b280e210c99c894513431a9c15949459b4624dc3d98c9c9267330c2f6c27d0bda04842398dcd1ae61b0435384ef267235bc17289450ae65812356c5bd077a61743fe45edab12225c9de847327de17bc2fc914e84fb1ab413e85ed198233543208cd319622fbc6ca935519a21b1403b8cce8d5b09f42f68cc119aa334c9c58cb68bdb09f42f68ccb32be33ba2f6c27d024217b435692db04fa17b409086ad17f634cc3148e9c8d5b104c66689a1134a1b1c3568cc90d4613bca9b854d0a9e1b944449535110d1ab603b8bed2aa2331a2fac36517d917b613e85ed25b632fc2f6812117f634cc87488108bdb32d45f68365126509f613e86ad0bda36346c4997d0242358c2fa8d8d1b1265944568641149e30bc2058e0102da0a1461c8eb11b0265cc646467f881638022facd8d1b126594456880b1a864a4461745ed84fa1ab42fa867f2b12225c93e96b30bda340233fd589112e4ef468c956d1ac917d60909589112e49f433f85f52d664e4450b8d611abe4ae435e872b0c8618c463e986d0502378416e965b1ca517d6090867f06c6467c090867f2b12225c93e9391113e1ed440583631ac234d46af86bd0c4e1cac60d903d0bee17d405682dd254e107c110845930c2357233fcd652b12362c44e88430cfe28ae2de97ee8cff19fc6a295891b1622743e58363287e360c3ea8c308cff56244508749113e202c1b186270cfe3e92403c2dd0d870da41c346ad8d861ab413e995f02421b1c6b98a2f14561a9c2778807082611cca998a82900f04842a48d39184630fc056853d0a663e62361c27d0d5a369c0908d7709de1a9c9f892f910751ab635596af024209f466186ab2b1222744218d75056713bc4a2427d900e09f415986ad1ac6345c1b786c305691f8e1b991c52fcd1ab61598d0304f90ace13e88070fc60aca0c2c5e503090acecaf82b28be31ab45f342b394ee342a13ec80704fa0acc6c68d191aca0b9c0ba85f12ad9203eb728d0c900f04842a48c8f184a34846b186410a7a102c61788071b0a20146a186312ce23604110880f02da172441e8e7532e65704c5f8c8c901f293c1428eb1045632341bc9182900b101c948862b100a203cc20969126de09d464d4807914a01dc1de8d43100e5a42690cc8f184a340e09085490a7a04841b19589112e49f49c88d210a923f22612d95f1a061f8c3638a311ade4ae4239863b184a59c46b586ad1ea62414641883b271e10149f74c9b817a4c6464d4d03b2be04842a4853d0fc601dc69c8c3f0a664f2c6114c8f82420acc6c68d650816562444f889710164ef4292816d1862310c9488c8f20b23512159d08302420acc6d28d770d9611cc9f8897910763564b388d028567562444e8897277a4fc435582b31ae143a644f880b2521420e09085490a7a3f2603b93b085f70f5417d4c0d86aa2f9a5ecc47329f5255635389448a475a944aa8c4b0a4630323f0c6bd0fc1212e3218275272506f61af8d451a320b9c13c81bc8e53362c68a8d4108121f84425872917b10bc636384732a66221c42284ef0d4e0bc2448c62f09de63c49eb85bd08b22244a0645f3a79233aa178c54f0dd2063c17885f2950721144438a8297d30d745f44ed397ce30340568cfe97cf0b9c5f34d319aae33b46988c4b1da62556c9689548fc30d7c3f04d4982ea3522291c47302ea1b046a485229bc74d740e04d1ba6060d8c1ae8c4e987f603cafa8c3e9963378c68d4859981621646584f479f3a066c0ce91592d9e41d2605c35f06aa0d8c6054ed5a386483418590da9da70b9c2c34e5984f22f72380c4eb0e0134ce69989e906c62fea2f8d2ef27120cec45085f088bf113c22f4d9982420d9c02d4d6d8172651405d4d0f81e20484b69805a951315cc31f92808b370c8c6c443d38052) (ReplayFast.packedGroup 6 0xc6e3448de5041e2c2c333425d82e60e340ff81fb03ee14cc31886c306365adc12e833f08ca356c4d49100867f18c433284450c22191ccab932726360d3a12ec6c306365adc95c828502e60e340ff81fb0a6630e41c3835120b21c2c318841322c61cd48a8965f04ba10f47f49771283e16bc3338b330d12008c31c8647180a17a41e882470bc62f846418bdb190a6244640431b8d860a140b9838d03fe14cc82c873503960c6c24984c710ca66141228919071a07fc0b981fb0a661b0c82c82850636131c39a8865330a09140e681cb092607dc24791ef0826069c12e97713362022c12390a117c21f04a208fb506123fba18dc38d03961b0c142817303fe14cc61c822b070e4164385863122c60c6c332866108b20974274842f08ca10942de899f2a1e17a430e8247067e1e4448cd17d204e0c1c0c84791839607341c3835102e607fc8b181e30e6a12bc0d3811f2d9e127c20a8103260a1aec3c89441123228ec4498fb521564e9c83f479185a20e1c1a881a5a88215444238791034a067c4a291e5274e401a4a2ca3b17ce25140aa93a71fdd2f9e7d590a12312623a18dc70b08f218443058647069e1a2434884e50636570a5f0d1891f592f7e00a809b06461f22599c6650cce191cc1a4a838b5e278253bc95b0489292e86c91c10616482a51dc3df07ca491a2a6c4d709a2153251ad4a91ad917c623c85f0945f28bc0ca819d203528be79081931e69289e7f08309060e42624fac6b32d6903167188e1b1d82031475e49d78b5a667a255c4790955140e2818a0a93a716bc42d428786960a1c9e280d103c110fe82d843f1e2a095c9d399e3011a3cea4e3c5e1287d26e6aa19414935316bc24996cf29e613824d2c6db3329214e42993272741267e36d98dd3092175c28d46839b6a12a43419748928b05540a490a4926705846bd478fab021e3a48ec70b30c5246604d91f51fd6492a47dce0f1c8a0c24725489180c636bc05881971b81215e3188fdb088d20167aa88048fc34c3c88e8249222d166e3e4829910ad0006018802f00023c9478399e31e3d12066ff840f0a96166c3f0848107ba0fac92a4481903a113c9158309218d047624082ed02391a1e340868709c5203ecef84de89970fa41ee92528983132c26048059eae50240a490108bb720142ed925f07ce49223add79b0eb60fa49214753a8661d4c27a8043007e3f62402c3e91009103e7378bdf101d0e66993840f088e02041cc48879b7a39240cb8dfa90b321646058be890a700b422383471cc61a4434e993a879b1b6c1e6440f881e111a40dc31306be2472407d12d029a054481547e19e261f847e3480587c60fac92745db87ca0fb4926450d8a1a142c04445d98bb2176a3f0c1971f411f2604d8cdd05fe32a23d8d7171c8d1ca6038806f065902a6054802a841f267c10792448dcf385427246e584c24ca235ac54b018918d628084790daa39f40be8e968bf746a490982ab1fe117c62d7849309c5166e8969047032e3dba2c3c3e900a515361fa8fce8a475b44b2444adae524c9c47942d381ba0b4a20ac49f06350d5607b8ffc8323413487d81911ee90a7e14f90fe8637057c8ad42fdad0209a431a8be085e3057cba7429fa062414213ec2210c4a0a7a0dec53d244905ce13e82fd04fa06f42a4862f02e60054a0b933912a65ff434083512802214c1788d611a2a322c4e3945885e3505ca5482f1198232dc6538bef18aa289c66742f185e2340463e91d71abd0bc61788cf31802319422d862b015a191468342f185ce05d4ab6884128164a0cc428e58837b05cc13e80152d4a52a40de8cd10e5230b20dec62f2d1e0d44a5496a5037a33046b28d010fc2306a0dec1bd19aa329c20a9964837b152429e82f108b25f7c7ce831b037a30c218dc40b0c82659470088af031a5f92178d3d70a9214f4932845b19e63514a228b3285970b2c52595f522910b2e0e3980f208505ce13e8d0f02e60bc41658473002a52a465e835517ed0b2e13e862f05e20054687854902e61adcb5294a92d1e50041a882cb26721924429852308b2116c3c98ca318a232ec1c1831a85970d442a4853d295a0b2c256992108b64f5c65f89f5194512b616584930176648451d8439070647ba178c27d002a343c2a48173095a505c99c854d12a618bcbfe868106a2500442994a90b0e33ec1788c088b0f49cc9f8935b250515366878549095a09f499c862f002a254c340940110a61a34bfe8649282e1c1c291845911f61e4c16f83832faa0dfc2a6832313ed153624784011f1e17a40ae91cd2c92075a291cd0f195605ca256c27d2d4a09f468781730c5e00542a4968f29520d44291854d0b0e34c432086c70b3612b422d847302ea4cd42fd459b99f617c46a64587a952148c2bb862f0e0e191cc29968f06a2152429e801509de1b0435385871dbe116c7698f9532223e42291c62f2d1e0d44a5480150a4634c42cd845b12f226a4622459b9aa626e467d4523802a13bc2c38edf05e2148a2c3c62f2d1e0d44a548587146a33fa2c3cc5732c91536323862f0b9e5a1435a997f07ee4b2a1aac45b26690bc622d89a882e709f40b99417267252a41788ca5198e32d45f684730ae60d643d885ff266a0b3c31c84590f250bc613e817329524ce4a0b801505e21b043538c0d0d4e1ff4678857305ca208a178cd091a6e)) (q (ReplayFast.packedGroup 6 0xc4c0568f931f2d02a61438001038e0e340b98389033e0d9cb2493df002a18bc38382dd05be413c0e981d10a6e1cd425781a72616043435b808502824b840c3871d1e1248a4177849d047a4c1416880a905322f7c8fe40a993ee3d940544287a952067a0f6cf091e3a410c7b2881d19d2452a0cfc001038e0e340cf82e102e60b7497b98dd1f6207442818001038e0e241c6836902e60b740cf92f70db6012c23c9095093e0744143419f82e600040e3904f0a6e067c0f6853330c907b60cf8001038e0e241c68369068605f40bd870b06a20b8416f904f03a607440b985370e6a0e640f68403213a14041e8809b082a38841d4441594c6286c6ca8a64880705cc00081d1038e413c1c682df05c20e6429b87351416100c04d84791c1639f434084a907660ee472a8a5514c629945488a5a873318c402684c514163dcc70a92e5236107b60cf8001038e0e241c683690682413c0e981d102e60e6484e83d10cba110c0f684131f3e05cc1c483690e160e34a1f9499082a419c44844438002071c827838906d2067c1a081d102e60e241b4870b11f61056051931687a30d0438584948733067c00081c707120e341b4834302e61c2c16f904f03a20e641e8817303a2100c20981c703a611e47058e7d0d0212a41dc898529323c744fb81ed20863d9424044038daa5edc2724399833e00040e881c707120e341b483430e16413c0b9839907a313a41d4d6c7084a61921ccc1c703a227dc8a283092119067e00081c707120e341b4834102fa05ec385904f02e64c2c0378e21073218c40cf84d7260a123435c849f2932112a1ccc00102e6074429b8533050f48ec86c81f38612482a0cfc173000207448bb930b028201bc08f81c707120e341b48343068205f40bd8351209e074c0b684af034e104c3188c59042e52642be943f077219747848447080a0a1c3c7819f034607cc01787a30f4a1e9c3f894330732019c74683a909ea49221cccfab07321d4a143c001038e0e341c4836906820d0c985806f02f605f462c821729320ee4318904f03a245dca1f865d088e10140e98f090282047c1a8816d13ee05cc25781a70f1e067c0d1802f015209348de854b237502a64fb80a9050d0e663ad886a850f43348628fb51ffe434a054c3092875028e24898648003000416e82e10152597c051838303ee07340e4828707325a8c22143998256007c06840a3800202a402382df02e6028c29b85051d5e076a051c0a92cbe27840b9873500020b7417080a92cbe0e6400a89f9295218bc16f84af0b5e1adcb8480d10e3a008400f80a3231e12740958795239a021497085e90bb643541e88299193e28747c9818d22a50f468a290c3220a48cc2a58dfc873305cc00080a90712597c1b49197008e4ae4385965f05ba18c4bea97090c8e195ccab834f07321a4434e880e85ab216413f40a980020b8416e8173015207dc16a800101520e0cb51800107a2609405481f703fe0e0c2018fa30a6625c2201c1ff10b231021e8d4a902e6000405483d103ee0e0c16f84150806110c4a7863102e6111402481cb25ca214a222c29f145e4084184917c8887216414f4403882a05cc00080a907a207dc1c182e105ba0b7c39a90712ee266cc42c8403039618c423c84ad231e0ecc34186552432620464f4403815200041c182e120e2100a20ac001015207dc1c185af1f46100e42c8a2724310eae0248eaf0a090cfe09982d5a5ee63747d840a9800202a4c128a8303ad0976b518532815352a4c64800105be05cc0eb813325ca0b8404481dd09b216bc09a90ad07120da414292b91ca609741d580a884bb1c2c31890f90caa100c21e88e283c34f5c599400182e60e3412e81ff03f600040e481f7039a0784138d65f22010786317812b29521adc00f871d0926138445a93d701a1000612e800103231adca004001888605cc1c6825d070e07fc0fd81f70e3211e40008191034a27049cd8c04834b199cc90846f07ee18da0c8d9bb0c5e1c1c0fb96cf067e105401289a531e100061c6844303fe07ec0d298b1034a05cc1c6825d07a20e1c38c84432bea27e438381e102e612bc0d3804f03221064880827122924ffc50481cb0a9a0b540008cad0f8640cc3c194d910ea0f7486641e1871a09741c387190c5e5b3c24e8025239a08ac66c8173071a0974b678025070e1c643178443093a473411585af03c21e4c3058707082a135c24995f513f21cd425781a705a20b0ca20886b06263c3420e918921c60b549d387c32002401c3f68fee883b477c7f391db0ee243ca0d2c173071a09741c3844303fe07ec23c95f506a227e40fb81e30e6a199c22c992108de021c1f883f70c6e047c2d7841d05a23bb41619441034a0a62221d4a904b909c68c4841884bb0e3413881cd04ba49b221fd18123a60a3c7c14271870e0e340fd82713376110c1c681f704e2111412e81a7087d11161c3812b088a043c3048f26888b04ac19f8de1100d10fe21f8f70888726e41b495430e160a1404e864704890cfe095802514ee08f2138c25d04e20cfc0f085af13c50c6e304933684e305cc1c6838704ba07fc0fd81f7034e0cfcb5b81e1026a0da438582851fd24ae4afa95432ee2394c04e86310636022c13886530886338412388dd1a4e479a138c2710ccd0f46323899f2b250cfe1c6825d0396292a138c27125c9) (q (ReplayFast.packedGroup 6 0x4133826f01460e141c0800511663d1c90d81c122f2160491341358002028c0b2832d04ce098413780c7010e0e141c081730e6a001442c88b324320c4c2da82c31352071414f40c7818e001493640c78146031ca5495f4818f028c0ff800102ca0cb413783850a6610dc33340a3829e028c61b80c7014604d4000414f818e028c2498001000a341409ac0150901031e06381730a02028a063c001014605cc83184fd029e16bc0bd80c7039e2782063c17b0146031c61b814f0716028c0b984c3026a5ef40248491034b42541b4417b8002053cc7385af000a3d0a0a7c0a3029e076461b414f829e011c0518493034a027c49780a302e6000424884ff02d2639c1968e1d04ce0da4385817b1d9a0d041a18533042e130462c41d9acbe053a0d2c0051379053e00281de823b5ca47c588f2820331245fb8fa5182d028e0008005014604049848d048203028c4f080050b5e076a051d65f02e6028c00080c7291a603c22598e6818f00140ee40c59ef23bbc814913b227a1f840a785868147001400085af2612597c0ec400582e6031c0028001261211940808005018e05cc0e3800126121ca423c80c5098e36dc135838b01464252062c005000204040e3930930ca040400281d3038e00040b9930903a2031c08e80c506fe11e440287291d9a14dc29982ef159a069424d81e1086a109498c891d0c8e194cab28fab1e3a3c4450a841d23124244a6c83e707ca49aa0f0c1730002001498480c702021ca40e8811d018a0dfc29b8533034a126c8d141a58a6e11e476683b32135047623c92e70d6e52a431b92a11be21a4427240c5800200140e380c502030014063817300024c24a46846531cd031e0b980c70daa00140e38001261200541b4885907165f1c7a588872e52123c24d84791b6a2672068c24f0b05031e0b980c709fe12fc00281c700024c2429b872931ce5d4c74d838b06d252a40d240c78002639c06383690c5e05cc29d8537000a071c0e990bd06fe4c24b2493e708f218dca5480d123f650ac0f0934d142a46241658313073233a48ae40c7800200140e390bd018b4c241d4400582e60314280800502e60004062811d0e160a1c29b82d50e161b54195801507020dfcc648dd91b565ca429988d7085e423c1d78e070202031c7dc42d582e60004062811d0e160a1c36a800510ee05940e58349065207ec344869d0dce1bea143c16113b6235a08ec11d018a00140b98001002a0da443b81cb03f6110a08ec173018a00040b088d713b61c1c1b488591d89031600281730002031416a872913f2132426392b9050e047429b853b10ca11141c089e0888b4e8429981ec850f126478540c582e6000406281cb07020a1c16a965706921ca472686890d221a74abd84e485ab0a1c00080c502e60e041c281cd02ca001429d832d04c20b0c14f881b22f90a1e0628001070205940028fa30002538c01293e702e60e041c281cd02ca14ec196826105865a8c42c921911660c4a062c005018a2782068c479295262c40d240c5800216bca71801f018a3784c7389dc818b00040b094e3003e031414380050b5e075c30d871b31ce24cc43680d0850f0cb4135838a818b00141b482d4800b05cc002828700020e0406281ed01ea5dc400c816533ba13fc8c7826f0cd1001614395f529520004143977100424f9c07a838120e20e14afa808b018a21640f684132cbe069ccee843d1fe6486482891cf244245e490f921b0552037c060814f07d20944002876a850f0a1c00a8173050e0314222448182d20cb403f90b0850f000414394a90757639c05d4287818a597c0b980010756639c05d81d7215a134c14343ab818a0da41d540c582e6000425781a70b5e538c0b08a351bae007cbb880b501f20cb428088d713b61c2c1b4885928f60312232c17b0c6a5ca2225c47913e9110e4d6844310aa255a222c53713c2238c23c86b30a025ad429944438daa11e4b94850131f90ece23c86810db658dc254853307660ee4217974b0ccd10767c69146882b47f4207c3112349063e0c798e321cd063e0c7819b1e7d100e140941487a345a489743c9af8a0ea21dbd0370326439a1d4c3a911990eae42c8e7887533cac7a6819d205d0cfe0c7902285df0ee435c84a885a357d483542879fd21a24b5a41eda0e644440c99222830f10748f140a99baa390a000c173000202a41438049026616bc0e1838d07120b7c16e82e11caa0eac1d4818709aa1334177418780020a1c0e1838902e61cd4054904f071a0b7c16e82e1009204cc72a83ab07520d9c31783d9067e073c2d781352c9223040c393df05a23f440b994a9231e103c0f643a982e60cfc0e181cf0b5e04cc1b4817d06820d0c1d48e151ee60f2485d821717e252621d5c2df07550ea623c84ff1cfa1a04b1b8c05076614ca1cccd3d18c50a1e0548d2c833f46248ec919905563f9a054c00102e607440e3838d07120b7c170819f06ce02a48bb850309fe0eda054c001038e0e340b98389033e0d9cb2493df05c20b7c82781d10a6e1cd40548a0b05a20a1c26882ef9ee618da168c38906ce00541c682dd0f920a645ef859b11aa4112143c00103a2074c0e3838d05ba05cc16f82e10712067c1b380a914160edcc6e9649048a3eac1ec80731f3e0a1c9ef88c10c5e413c39a81ed82e611e435b8637302a598c4fb934d03da) (ReplayFast.packedGroup 6 0x1c01e80fd0d060ff44ab4683800e059401e80fd129651d201ec71d000e1a3434286830ee200f437e4771851e1a0c1c3471d8d0a1a3434186fe8dcf072c3b8853c8d07001c1c299a28c273bc4299428f800e1a3434181670a021b9c07e8613051e31aca0c96d91d1638a41858eb2851f184c34186e707fa001c0b380fd01121a3434283830dfa09a414746e78d1a1a1437386130df91b9e3418007007a668a345c0070aba3bda147c493051d1a0ecf280068c270e0400345798d063912223c0630aea3b0c7818dcb125a39ca14fcec31c120be473940a98c065092003cef9000e124c346868501520a7c3c880a907190a860d393ec853f0a8414f85790d160054031839f0c26180cbe384470a651a2e28880068af302a414782a18c16180c373429f800a02a4003829f0aee15e42808afd0022018c72d8ee91ce6382471e8eb304a623f4150429f81520a3e00286df0d1a1a6434d86851e92382475999831f0d02a62bb8579000e140457e86f91d560014031839f0aea3b44ce199bf167100fe2aa8efe800f001cccc4011807e67646f740079b6a05849858ef91b6a05840038ed11d16010c755868d0d0a1bec32e8e9f0e3a00143e4881b051e1a2c30192a30c2a1a6c1a68063006a236400885af01e6397c3a98dd3053e4fb405494d8903700543f0c6150d363c9a147c063006a3afc71787e11b7639847478e7b07ca0a3c0218ee48f935c4400f94e2800f36d49848006843f018c1cf86130c06111c58493651d6d001eb6f8063073e184c30187c9088e1f0c6da8eab000e00142ba85af15ce2c2459788ed00ba1d4c733821f101d1f266da80072dbe0014342868d0f92058447792ea8d1736a472180e31b61001eccc800706561164002868d0aee1a1437d85bd04de119c75488f933ce23a447288df0d960efc203868a853f0a7c03140078d0a1a3400386fe901f018c01a874f2886353c7278e2d2f0e36c23aece471c5e38640d48063073e391c75b8dbb0eba38ba403d9c72db1092671f82491c811e9673982491d15001e00387c30a923aac36f8063006a15dc2bd85af00ba1d4cb6d87190f4a394471f89a71c811e9600286df00c600d40fa94430f4a50cca248e6d04923a123f0ce4702a63afa3e4c60b0c0603dc33240078a92001c30586030f925f1c33247c98dbe152472d80632e0e3bca3a9cdf50ea51e3e3c78deb1ca100fe022803f1bbd1f0e03183e307ca3b82003c0631de60f9400286df00c63bcc7748e09000e372a3d8c6fd0cba0e1a3cac00104091e4e0b38001294d1e4632e86fc800b3bfc00080048dcf58243324005800a1b9c346860b0a0224aa002c68d0d0a001437f47718d1a1a644e640058f221a3434286ff1b6a4c240029998885b12cc3b840058c2a1a6c0028729002a3c9a002c693085a36d40b0868d0d0a1bec3c98063073e182c34c8603000a5244cd14793886e03e4b85894a8f231e44040806d01fa3b24a3a47918dce1a3434286ff0002632a3c7c15502a63912373c6e71dfd1d4e72881491c1d1c6602180411c251b9e37385550e311b9e34686850dfe1d4c0b0930b0dcd1d6e74182491cd51d4e031839f0d321c12373c6150dce1a6c1a746e78d1a1a143738ef90aae155437f8db5334603dcb7e471d84a2092c72e46e78dce1c7439486030e760da2394d7170f6236c40ca8e2c8e3b060c38dc5490a6e016a38cc6930a2210b2373c68d0d321a6c34986850ab215744ac46e186ca2d321aac0f706aa02ea281c503175d19868f7851c885f182c30181c707064eecab1842e8beb182c30185f50cc11b0e039807125151a0e720830b1c1d194e3298e45028e383a329c14502a2385a31bc1d1030518d630586030cc20e342fad9ad0cc9176e62580ad1aad16d602891f68b37192416545839f12461c14791d88897192431895470895152e919854b246d065e890903b032e3d8a2c0c65527b5105620a90208a0b19246074503971e0bfc5d944ff85b222ea274c02309ab18b4318962f2cc6199a269c961071913460869864898f0d7c5c444c39f9a06cc0d68fbc898357d405d9825059912fe5ff8198892b413ca7a8a7e891b42f482744819b96396c0c68e3c8887110c18483071e5a41dc0c690808887110c1858f5f223e06348764465893e456a225cff50c39111631691cc88874214797818d20f110d6aa38a7c814f029c0c0442fa5161982212cd2906c617d220ec36306ca2d3a20ac30908290f6e21a842512390ede333826f0c924ce41d782ca87672874886433f9cf20edc19f902e875f02141ccc08706590c4e5ba8b4d16ee62445b9418ba28a41840c5910485df47ec4b084e481ab0354ca280d285ab10dc6f442cb8cce590c332429f87b60f9476b4287a4a2462a13fc6650cce191c2f44217922e295c48f41e182ea2e520c7c18f04fd077e324854283b314fcb538542818f000406380010a8507165a88b6105fe2d720b9d6150a7d053e34086e0826b1b6471a8a8c818f5a9c29f40a385fe2e32002c01f29c61a0a000c173000a028c06381fb00020ca442d88d711e60fd403d40c7829e000405181350702031c0e2894f29c625c20e2c0010146216409a8381244504d609a814f8002028c1c096a2826b00040518165065a053c09a417b9c4a05f4015414f814607fc29980c700020e04b688c39129e09bc1c28667085e)))) (q (q (ReplayFast.packedGroup 6 0x1a0e34193d702e23e9411a4683852e1a0c1be866b82e23a54337866b30e51a0e5f181710d42172214bc627184232040b884090c8609d43418e94834334cc3aa86ff1aee35646268a8f1526101c315860302e202b441e88411cea202c3da8799083e068c0d0811f03ca3bac35c8cef1b420884ae09973118a0a5a37fc6a30eba189c37f475d98324cc4301475b82e23a523aacc4b1b4e355c30181710d433a5405688410d421e6441f8eea8ea70d745a844d380061d14c1284d314f91d069e08d868e532f245d08091176d1c76333860f071a1c741a74725a76a29fa38ec9331d011c665d28d3319263a5237ed7f50df91bfe3888897277a180a37ec62d12d91bd61c786990daa33e435985792e511b9ea71810f06911b0e1b28b608d7f0d941b18bea8d37101c313984d308215c45e346998a8e15b22fbc5f7088d1a4e35586a919711a3616e82810cce0b14c0b99948d172c4ca9d8b068d0b1a8c58994b516591a0e3378f5a8ca7060c0c546158a6a185231ac535296e2a8a30acb0527e22c1a309d3391681182e0b892f10b9214942048d348c0705c42e48525081234ea2fad5970be9062e0c585f7b00e17d653f89ff203916160b88a428af71acc38486d1053615e600196928aef14e42b6457596962c4c5968d9f103e2bc2285c549024112065888d131655118ea8594731705117ea508ba4888f111c9698a7e888f27843a28a7c885f0dbc57f43ad8e4e438218cd82513c10a8635e9960853f0a7c37a90e503723f2a14fc6f52281062e4f0818b0e8a130a14ec4c113c10a4e1b68b02851f1a246cd42498c861f8a11dc16d27550576172815c843f146418c421daa1a6142107c689041d018e0428062807b142c01e420d8c9e08ea0fac6b3075906963678ea482bb0de46f9414181b63b3a059c20d016502a67a5901e80c7021c73f405d8c521d0201fc6b3144100f634387d2800f459404d4005820a06bcb9140039df2001434686990c2a1a6c001807300da01bc00381410ac610e4c9d97d11d320d3c0638188800f000c03680070152018c01f853100ba648401e403f8006001c054805d007d018e001800700c602a20a0c00333ce0014361804d009601242bb8ef31c52670c7828edc81530014361804d00921a3434c85750aee64ec80c89af1492290452285bf1df9018e02e8003000a15d42bb890311fe23d447c803f0d464d7435f85bf09d65a7202ec007018d00fecf380050d86013402485750aee23a447f88f511f216fc4b5403d808e013400286c30aea15dc47f88f511f200fc47240078a5a001400186c3009a012c024868d0d3215dc003993b007a15844d7876e807f16fc392403d8006011c02680070d321a34c9d85490ada124c2958de72e1667ac8e8812111c9001e2ab8005000601cc91440039dfe00fc01e800700066774b048446802303fc0ae4007807a0e0c01e8007018e000c008837f092658240028063073e15d4b7899bf1675004601e9609000e031c0018063006a00fc72f80111db602a40a0837f05ba0d9ccdd89b1030618dc0d3805d0ca64fb42bc415d87fa3a6a0a0c003007e397c76d803d00226774b048007018e018c01a868d0d260dfc16f82dd337626c46da8a850282057402e8e770af20a84a5840a9800e1a3434c86850fc206940ec403fb40a000e01e8007000a66bccd58003277638e43734003807a0014301868500064a8ccd583f50cba66bc3e180070c2a1a6cb6f8db504920d349b28ebb1d7238bc01f8729043d00fec12965f08263774501845e800700f4002865d0aea66bc0038063073e031c1c196092dbe2cbc0018ff70a622af45848e6704422b9a001c03d000e00141c199af018e19742ba96df1b6a0dfc3c78b2f06a216f4167806304922cd43109473113e39d43da8585157a087401f829d00063ba201fc575165e1884002809b0bee09d413c97a315a62be4af18a86807b02a401f80070d0a1c7c2bd85752dce0014346860b0c2a1a6c30180c70cca677401e842f12a60d3c0fa8a86807f00fc00285f5070d092600387550c2507d6cc590ae807f00f400380050c2a1a6c2178f26807b001431a4007800e155c77f4007807e14b43e280070ada201c6da400783ea001c01e8db533465824002844733ea0214985403d8ea601740fa80070f861524031839f0aea15ec39499a30492666c38c9a052dce00f44078ea704a6399a124c7290c2a1a6c1a685490eba3aac223868d0c161cdc543805d0a920014031839f0aea67d41fa99bb2df200f4857880f1cce087446d41f58c16180c295987c807b00f412481f50f4e2004231875a807b018c01a8069288620842318e4e800f1f0c2a4856d000e36d4cd1960906fe1e3c14799cb1e1200f40ab9733095e13640088063006a3bcc7399a031d6500f6346860b0e6e582400286990c06666c32f922907ea13942a3812100790a3e00399a306fe666cb04878f090200f60318ee91b961e9400140078a56182c301987a800b0014003868d0d0a0a3c3d84005853e018c1cf8f6b007a0a4c002868b11de239446f845b1dc50a7e0038293007a124c0028575051e0a7a003c007007a012c002860b0c2a0e0ca378d55119d0a7e82a877685271a1434686ff051f00f4037801b000e00141c08eab11a604ac14f403d807a001c37e81670d060a3c346868505260e1a37ed9990d07) (q (ReplayFast.packedGroup 6 0x4063ae8445020218a43d882971a6d118e1cf845d9a661bfc6ab85db0c06189cca34447834e151a222cc5b1f4a31e21dbc2dd09aa4f5a166c96109b6426c1c441a19c660b34a6240c19ab2313430184090181035600186d522c6235c4b08f8b09c903060569332810b03042b6808501aa14e40d08aac81ab0214060856d0a72631406a8aa3153e528c9c488a10ada14e454b92b51535035604280c10ada035430a938911422adc95a8ae081ab02140608dcd01a90c063a08b1c81ab4ce406a41a395963cdc55840d5b18a03540c5856d0a720edc22e418b8d4652dc57b882b157503562b685390316189c20480d48317192434640d58ada14e4c628953302e1a0434784450952601c06a8a7d02da4c24292838927120d44450845e810b03042b68085031614e40d08ba283170214060856d0a7263140c581a317722ec49f88409107a501c2b68539176263145dc83b716be2dd43d999733201068e06081a18ada14e432487370d021a3c2fa84a8831715b429c98c50d6653bc14d81a3134616f4b4c847d0916111c5dc8bb106022f3a042c08508f603042b68539318a06840c183b703162e34ab38b66876f0b741db941c834315b429c8649318a1c2439b9339302e1a04347868d088a1a4c35f84a901aa06845ce8b9b19862dea0d0c003300e29f49b8810d0056029430f8711112e4ef430540918006192438483550176020403f859a810b11ec060856d0a7263140428183096e17dc99c86530bd20684231809105ba0eda231c64508c615ea329d8c50ada14e432945f78c9218b428294cd0bbe61f4170837f319e21da25bc0c108f6021425b45e986ca1d4a2bdc6270e521a8c388889f0d36225a231c27b04ea2d42042c56d0a721924c6287372672605c34086910d1e1a3422284a9300e021432f860911060d3c1a8816d021a17dc31385390342118c2039558810b14e406a98c5300e192439b86912672189c4998389071a0d4416f85e9010a4c2c1a78a7d04e606842318091113e225c322869a88f7373406041a38af61c12048cb6b01222dba0d0c5392f6a02445d540c18ada0684060847b0a6e1c745a58b11168e2ab458f86bd09ba068c58044dd82ee498451641a3955a2b1431587b115b6192c0d1828105ba4c6437e92d30cce0b14086811309ba26d4775471d8e3a1dbc342445d961e2aac58e8aff15b22d04313857308b91dbe3aa876f0d461c3c44b927d32ca45c238ec7550f321c749c08b048e3b1e9435e86a3253252f444b927d0e56190c9b3871d0ced1e965558b1d15861e9459d86a90f622b640d1816d08c23a523d8c64106fa19d23d2c62d2d0a4f5c5a0888d0ced1e665898b210c4e2d243518ac70f221e6456e81a302da27a474a4799967e2b1c322827512822bc23c8caaf0c5a5a149eb8b450cee4c742b98237846209d411b447b8342030423d8b1108122cac2398521271222bc5a58b4732ca2c7a3c7d3d10ccd11ee0d080c108f617fe2ff87710eef1a8c3a0996511524f34a5e868a8ee30a845948b1d08e610bcc39476f95562bfc8e48ac28eab18a43138ab68d0b2abc5a48b1316062b1c0bb86a306b63a5223dc1a101821a642ff82a10d0a11841a886a326da253c1c4817b0cee538c23d864309521cac35c88a9321a51fa342c685321a117c44b93bd066636543a0cb15296e2c12342c62d0d724734142816d0e8117fe3428b4888c32b0c1b08aec86672c3ca518b2881831acc1c780c10daa5ca42bc91628183030435989a30c2e0ccc5a58b11167a2d0c5958b0108e6102431d85212712297c562433381820ccc22bd315321e2ad2229d32315ed0cce30b990d0d66268c2ff845f112e4ef493e82b514d6528c2048525162a2c9c57b833330810306001838f0d66030436a97292d26458a060c6df0d66268c02b86170eaa2d2c95e8d9d16222cf45a18b2b0812188c31d84730a4220f441d9389102a501c4288825115e4e749718b1f077e115c44284611866114c25e80df012a03042e183ed339d1d5630b85470dea0d440fac94f07160e240bd82e129c607d44ab46f5b21a1acc4d185ff0e2a225c93e9391164e657c58d42b5856a4e7458d45ff96262cfc0488b2c88bf51cc38886ab15d110965898b3f165a2b1c35489e929a906862a481a1270a04820bdd6d102f50ce61bd930c83431a6437a81a10672109422f84c7898e2d7a22fc36516a64e2c5aa44258d862f5219cc42506722ec45af8ba30c82117c5ba82dd27ae199c31685bd179615c42ff8b9703462e240b695c12d06172222fc62b0c820de433a433988be1af43518d9525322d545cd9367294218a4204833902da19e44258b8f03462da222fcb5d17422ebc314864108be4f5c3168bc90ae21aa42ff8e95172a1c760b681a288bf19045b998c10ce910965d98bd517a62e94351840b0c4e1c4474a889f112e05b42c293bd08be19e40d18b7726562d820d1c2dd05021c720d0c1a1034617cc3b786bd084a0d440b885c9271222bcadd838b05ba2f941af8c5c8be71d741b185f28d0734e46418171081256a4add41a38d061dbc35e81a30eaa34e20d1c755184605c420480ad0a4a21049c48799281622bc0d188392b76047c6858c831dd60b743258281058a1ae4333838d09ba593c4da476f8eaa35ca341c6830ebb1af435192992ffd1a0e3418d370eab05c4350d7650b91) (ReplayFast.packedGroup 6 0x5dac1c640b98d92118c98c94c5017108ae0c58d590046155c22c8bd502e211b46bb85c9107a2054ab78ca12632677462694c50969062e295818a83eb02f422a419780061c2ca49418b8002008c2ab84590316060c0cb81f50456140c889817527162e32115c1710eba43944408cfb17f2342431385250c8220f44058815083e11540cd81b30cd507d60c585850306008c2ab9112832f087c011418b8046087c0c5819708da07d45bd8c73173507d69c58627175e2df406286a306c60c8c4ea89d916d2047c98c94c50539065e22c81710eba065c3508d36832f189c2048525107a4e2440588a1083e663c9ec418b88b2062c5d2862708122e2ccc7889f1016107c0568b60831705c4649818b1a7617249c488a12d1230620c5cc9302e234cc74a4101b2be2caa067cac7256a2bc2062c2e516f9030631896bc810b0e4c1e240238a5603140678085018a008c06081010ada14e40c58b2b16022ab40bb92f11082502c4c18ac48317547c24d84890a72065c0fa8b071652062c55141f58a7207d435186c108e652dc30a8af326c62a7a0facb1d03ea2aaa080c0c50e12021424d86d129de03042448c071395030608080850936122406280230ada14e4a8f80c104562cac5a38b1f155a2d0c239829727e108ae2b6951f018214e4180822b160e189c59385731546192455d868d0cee0ddc11b422b8ada14e4180822b0c2a2c3c54f8b0d08e60a5e41d86c12b3908ae29c822b0c6a2aaa115d4b703eb0ccc5a0847310761b2cace41019b9a03160118101018a07d4115856c84e70bfc587422b8a6e08ac3b78b4716022c7c55686bd09b908ae3428b4a83eb0314080802305de17fc6e340c5810a07d42b68537071e03120fac101004615d40fa8b1116562c0423994a1271222bc363836f31da2c7a0fac0850046126c0808575134608ac0fa82728457347c09f41f588120ad445493790a42528c337867d15ee114c94d413f86de258a080c085004604042b6849b091204fc0fa82b1163e2c4429b8aad06f6190414b8ac5045619da158c49b091204fc0fa8537052e1d5433b931d0c864c345618675163907d624d84890a6e2d245908aaf052e0c4c33b848b263a2b1c59f80bf04ea1eec5a2413f85de04fc5888b2b081211cca50883d271239d41cf8ac515de18ac94f8b3d07625a141db8b430cee457c2b988b6827f0bbc15081a10d4604fc44488a90e56190c33b82dd0cce60241c641a1961e2ca45768461103d04062b681a10202008c0fa4273960e657c58241f58a6e05f414281f516562bbc58f86c708e60b949f8883b1d5a37dc59e41f58a6e07d46fb83510de906862b680850e1603120becb2d16962c4c57886cf08e6528c35582e5107660dc4128ead168a548c59f4101820215b209fd3cd26f20cccaba868a8203021424d84890046040429b81d302fa4c6433b800302da1c2c09f83b12d0a415c36e413f827e190c0d08755270d06863218a69165505f6001817d072e1c2c0fa8341068606841bf86ef0ccd068600187030b023d3a09fc425169504069b897f502da021424d8489093a008c2a481010a8e068416683b70cee4c74245932709ca1aec09f9371076e122c993931d0cee12347848d2502da16f4b398319062609ccb0f831b0c861cb408182cf115a1ef4a038c99207227cc1589722859b000c38582cc827f199c16793df2c5a04fc321872d11524de49e683bb0eaa0eba1ddc5c9163d0ebe22f930d08c104fe5a58755027d0c66001870b0b7a58bcb3985810cca18e4189872d115a22a4a0393790b923262189cb4b16262c8456387550f210bbe5968b4b162652dc5a44101810a126c2448100827f2c4c563889b1689024630486110cbd008e011857700460244067c5350ad902e614f906f027e04f400f807d019d02462b68085004602440c1849d13c2000c324870930fa0d5427480b8832f1b5c32692ff0b76617497695108183192436b92ff0b6616ec976958e812303040428023093a4ce4c0b829d276a0684177824501224d340cb83111e610bbe99c8651050213fc3df4217886a0d3a060cdcd004502ee0ba852680eb131c000841c804715b4011808500ea085c01180c1010a1274244849b0a8e0a5c24589e1063202e405d8667003e01f4c739835026e3832115c62b0ce9085e38580c1010a0316244849b05dd01d624e836900ea21da011c003301e03049b897f503063844042849b091212740b680230a920edc0808547095e122c69294dd264e3c2422283a9048a0d448658fd109b620140629673077608ac10b83af06266304357832307a10c4e7c08f7f21be4d7c2c340c580060d0c1a8862d123a18e41898447000616f42c78581071a0c7406298c1260e1aba062cf1d0b3216e4062444799ae199a222c71917a9040670882ee8183152429b8120804715b40428101034e060c24e8489093611141cf80c100461814306847a8047111c01183b6888f069c269844681831174060447ba7ae61f4223c1a7075a2832222c1a7071e03542234023804602e44f04101810a122424d8101088e11140d3829708f5122ec6e96850db60eec6f88029330911ee364846382e26384341926125c511161cf80c19ab203043158c4c85df03542a34101810a111c0d3848909361c2c06a8463052e17cc0b88100852f000c385864b0d1a0b7436d82ef0719))) (q (ReplayFast.packedGroup 6 0x15b428c98df08ce181c295844900de01c403999b28adb119c29585110add149e13a8a788a430cc477341b383660aa40a045138c9e4c9a27fc35d06b62a5a274c0c72225115e42c845689bb144c2878e5484f70ba413d88950cde05dc93a93f5112e1f9c38793890bde4fea26dc117264113560be856a802f15642aa801689a701249f144c7a84e613a20ec41d0da21b542a044bd8a7603c225dc377188d12e6171822b0e160b941748ca886af14dc29d83570a6e031c29b832f22c90d5e0008b3683eb0d5c09096871a8504860908b9d1a6a102c58381712ab207d225bd31901661d142c144b5a6324f5ca3b8312891322a49bc97fe82431c341ab854902422c1a1abc3570a6649b40638b0688471504936441185ce09e4cc04357802a35041ab8d45160e32dc0008b9d2d4a33cc9018c1086af00546a08b07282e33cc6088359267232dc69f83570646108c63a43158daa1acc23c822a8317505c18a93390ffa0c5499c9687166252a41ab81fd164e11cc0d29675031622545544315862a16743179417002a52a4b47968706ae0d4457c809b15ce475c0d243158ae616743179417002a1524a54968f06ae0d440d281fd08220c5424491d715c90c5600a8b0f158618ac18a44898846516419187e709122b82208caff15be2bcc57b82e50d4e208a0fed4170db211e40fe43578c5e0b74c7893d7324e16d20c5d3390e6a062c208835689370efc2778c32882352a4583879f16190d5ea548b0483171cd499c801504f610241ab862b08222c6c58a818b09134e24a5144118e6a4ce413d8411164e5ff4c2b835132551046a51884128165ff41a8945886af4d8455c8ac11576116c4094315802a0c54ad594a315561cd459443158812005413d93890316184a10ec6792501069656581a315ba069410acacb06ae068c56e952d28222b2a0d2cadb002a12da0d1c49b15a6068cb588ad083471cd456581a50cee2a6436c8c3d08f207f40d18ada83fb192438486b7295218bc1158fc5082208520d2cacb15320ba424d8ad32a5a2b4409781fd15b213bc10e95691c4e069210ec1fd15b2126c5698ad109de2a6456582e90cee54b40c184891c6e06920feca9915a22b2c61e86b3043a2b5c2b98473025e1b3c56582e92a5a21f425c87d109d607f210ed52d15962a64568864d096a1acc10e946483fb0c5418e81fc843b1934368812f0d9e0ba4117957d0fa21f5c43e882908e24bfc109821d047a275c1de82610e0212ea25ac12f0d9e2b2c2b8867915aa4e5cc1083bd045e12f43ec957c893712d4568849b15322b2ca9689c2896b126c56584890cee060c25a8add0a6a444a25ac49b15962a643988acb2d160d5e1ab8ac8893712d424d8ad0896f0bfc56c44b5896a65ac56e44b58d8e2b2ca96813f05d20bfc56c8acf08e663b4455882510fe60dc2b88ad72a462b5224dcacb119e14dc39a8add03fe0bfc56c850705de15aa246c6ab256a0d84af4448b85422cb43608b48891305d40bb8a9888af115c9a443c181be113c1e04481896647fa23dc18322261196ce499cc88c715540be446184c2606a22fc17d0ac2144c2878e550cd25d4c1c6441ba3de166a1e4c13f15ba0dac581421b84360dac1bb8b98867309548bc42ef8a2205f2139c6410ce904b609685bd10c507d660892b5196d07861398af283bb199422c841a83434b1c5a2418b8ae618fc3ac417d8a5a005a09dc17103c104761e4833e802f008c2ab93b3002d02e6365813a802f02e400b8b4b0046155c22c852b16221024236846b163e05f449f8b470d7a04745568dc7158a18ac0c582811bc263e416e864b058a538cb27960e8317190456d813f0ce9047626e8b0106f61ccc05e80bf023905f658f86410901047698c8676802f14ac05c80230aae05f40c5811d002e45c432081a105fe1b242178c9115da1cb417486ab235906869c58af2802f2c4c3138b0315e2005c68f8adc831705f405c80230aea1ddc10f877082fb02e4011855708b2062c0be811d034267743aa86c9034e07743519539270245647ce95990cfa2ae457180e11fae0d8419189d883bb2c3c58e8aed1586118420486410d564ad474a889f02da20540fa81dc834311e4177411d91ae274c08e417d834205f20c5c0b90046155c22c818b08f2065c177875527022c7419c8aa085df2c4c5a48af106460b943138af1158e033c98f8a61113e276459f880b023e1ae4cce967c8317062c0d0c21f0eee06820c5cb13165a528c9c488a1019d05f60be82ee817314ac00080b90316008c2ab818322260f6e0b88175172d000e00183da86ab000c1aa445d80061602225c00308c9111e001844a842b000c10a42fd80060bf2222c00312390bc600182f0886b000c3cb44278006456a04ec00301390ae600182b8884b000c96f441f8006627a20ec00321950f46001985282c7000c0b143c580063a221ddc0031ef90ede00198a88763000c4b043af80064e3a1cbc00312a10cce00190f88633000cca84313800661b2052c00301490c0600198668583000c16042cd80065f5208dc003023504460018110856b000cb6341178006045a158c0032cc90a760018426852f000c982423780061872115c0030d3d02e60c58023000208ac05c8ba30aae67749e98b5e8173008c2368557017208dc36d85f133ba341211bc6c908c60a0416e864b302e) (q (ReplayFast.packedGroup 6 0x44a40428fe71ed203840ab85bb18fd055e0079129030e42ac0a281a703dd01e6007912900f2478c0c390ab034e051411987a301d2055a119d1e909261dd40428fe7001e44a48f581d321e620c482041a3810a15ea03cc187215602147f3807917ea05a48bf91ca830f02142ed8fe6810b021487981a3001e44a48f484932082000406d81a7030e12bc8f59737212642aa0d1c187095e021487991eb03a242ac007912923ca054c00080db034e07bc3d090a10efe4c2443a9040830f47ac8ec8001017a01e40d6853d1f86068c99c82ab04864662085c4af225502160c3808502da02f40078ea123b2075c15591990466042c87b98b3062a593a119c00f0719061e0b6800f2252036c0d3904113ca061c104c7750f463db20c3d041001e20c48944157800207ba042c00f225228643b387a101b6069c00080851eda4102042c001001e44a450c87670f42036c0079129034e021489b90aa810b003c89481a702ae5b6404291cb02a207ba042c00f225201e40d3832d0a0207bc0a991e4801f47ac0e68fe723b2003c8cc82c30556020e00081a4801f003c2578419215647ac0e390f3021207347f3804100f2069c0258083030e00a4103820d041645b41eb803323be12cc8f280850a35061e02580790a36020c151800f083242ac8f581c721e607347f3804100f2069c1ec818723ca12cc8ef83f107ea0fbc8f191ed23b640b401a8f190ed65f2cbec91cb04aa1b948b68fa70591061e8f581cd00f2071c8798fe723b20ff41fc83f323c6476c8ef83932f060f0a042c09307fa0fe48f191db2e860e4ca674083810647940b3804b23d647640e68fe7038e43cc03c82430b3a07ec28d8eb507fa0fe48ef91e323b60e4c1e14083a3d6071c87981cd1fce024c20c90ab23b201e4041878d0612472c11e802103f60e048e780b504121482041c00f095e106485584b323be020c8f691eb039a01e40c383f123c640b404241878096146a041c3f513ae16b41e9400fa3d6071c87981cd1fce024c20c90ab021247640d3808323ca1a543c2876d001e478c81697432e8a3c648ef9199054636e48f581c721e6069c20c90ab0212020c8f286950f0a1db40e68fe7001e478c81691d901265d148cc8f19054647b4042d5e50ec645b2007c1a7083242ac8f581c721e6042404191e50d2a1e143ff81cd1fce024c0208079030e0f641ff83f707e2476c8ef803507260214007859d1db2081c120418781fa106485591d900f207dc1194083883242ac8f581c723b2073403c81a702ce0b5404180fd0465020e0d391eb038e073416a80790106013428d4083a3d607348f1902d083242ac0e38fe7034e477c0c3808307ba450c24b904085ab0ff41fc83f3030d08ce6c98232841306547b4414b84165c9203cc14b230a01e20a5c41900f20c74a4d912881db16ec7f340839a9607348f54079810601fc04391cb1c3a099c137919922da47b4104858f225201e41f382d523c60fac8ef814b082647a421e91db200a0e4c1d287f70fde1eb43fd96512e760a8c0768d4a8297478c13783e704ce45b403f8087010638748cc91e9048e01fcb1090f30b0a054c0a585868b0b03a401980430e861d9c702858487d7472c137807907ce099c8b6803300fe021c0418e1d2332010c2c7912905aa478c074824707d6069c00093ec87d705140a9814b21564794492904085ab01e404381ad05aa47a21f3d1ed035a0fac1f391e31616476a03cd1cb0b1e44a47b4826722da00cc03f8087010638748cc820904de091c0d391d900f23f9c2dc90ab0bb707548f545c9a1e616ee0e991ea8b73476403f808701063874119c311233101e60709199008647b404682ab2e8a1dac3d582330622167476c90ab00f247940a998fa8b1f1064855807f010e020c70e919906224bf22c3d1e50926410220cc1ad0832478c07e8586883306b420c8587947e47aa20cc58723b215548798159010203bc07a81fb0b1e3f9c20c81b9154116ce1338a6f0d620cb22c7cd4b23d65e7c26c99868b0f565c0e591ea8aaf0ffc4e041ada3d216cc0d690ab009213ac2c7817c8aab044c0e19554835b47a40d691e30aae47aa0d6c55523ca0fa42dc8fe70b0e44a40d691e90a9205f402691df0966200c44945558aaa47a22dcc58723d2011c2aa817c8b6747942aac55523d516660438247079e0e4478d458f8ab247aa2c3d1eb0ab247a22c2c7451fcd160e3d187752c5506b682f949b035a395a2c0c1072e5506b608990f3035a47622bdd65f1fcd15d6082963105ee652a2b4c26f1c2914be7f69201089e47fa240c4812409142e4cd8fb28893080c100808883f319742b740d5b2d21b5428380c1071e1acc67c847903f237c406a88f283f31acc36a85070af23baa06ac53701a9030623384490bce17942b480c10a0e297429b84d303f103062b48dcd089217942f385bd08ce0304297850b0a22119c2ba81f9004515d647c88e51212016447445699b9a112423385690daa1bb42ba86988ad315a428884790af515a629585688aeb15d4224820101ea17942f399b08ad3119c28885691b9a151a2bdc575071e1acc67c85792d6915de0248a7c8aeb3734233852b0a2215a4b259635129a03042978575009626b42a3850b1bf223e44728909034a203447445758a2214644a6456d96962cac58f880d1685008e011856e8893) (ReplayFast.packedGroup 6 0x66180821702fe006400d855d0ab200742bb8914803b0c0410b801b0ab2011c02491188037006c00c8217081a0134023806d265a25ec00e897e80db05fc00c804d008e085c48a8913003b149cbae85e280370064036806f02fe103405a8047009201c4039899714a6248c00d8a37017e04bc7d9401b816a085c0c4840d132e0c0400e804b008e156446e83830bf60d944b2401980da085c037817f081a0c0405a804d00360064023804900e201cc0c3830d0abe06048bd890d1226248c1bc84c6861b107c180c18900de01b43ca8217842e006400d817f0301085e0238049319201bc038806d00e602d410b8a7d1245085ec64841d003a0624023890b06ca57e444b927d183e4e944879319121904861a8919e816b02d49d980c7031102d69d990cf0312013400d80190a6a14e40c080b50242246c48a8913121e0efc0ba910882434ecc00c801b0a72060426940b58032006c9d98539030214d432490cf003a1c34036804906020c346e687370d22085c1a780b5024215642af964a861b246c48a89130f3e24320b7c30d006d00760b7801d06ce1c7c344818900020d9c42f8348803b011c0b793191322012c024801d219e254c26d86d9149e05fc25d8920803b06240008a95008e05bc98c899112420df4321895d009a012c00e83590b6e152c94385bd14ea293c5e088ad1cea57044e24359924225744c88a81111a28c20b7c40d02de00544c8835912b905be215816f02ff00040c4416f881a26440c4801913de006c023817f124205bc1b88a31017e3eda1acc189003227bc1ac801b06d200040bf892102de0dc487e442b831201b400c80b500e201bc196801b000205fc095862f08561cec102442b8312012c02484430855149e026804924d263dc92d4475a356106618591f08243433c0908913123624344858911122a18f42b982750c5641b2090d0cf02422a045188a4f09b643d2090d0cf0832281c090893d13f615ec4ba86290a4d106631384190b0e16144bd8a17151211d22c2c627315e16122c3c047009228945228989025e191405f8dcf20d9106620c897b04ea250a20cc047083216164bf94b71315160e13a98ae8a970134025854a8af707d409789108aef0134024934e8a97173c2db44db932208c454043019c061edc18044d3808e01248bd44cf92fe08c452244c7a466113c917448984ea2a22222c2e517b110360258047312d085620691dc831308544818445031600540c44445842a5a94481443d8c8219fa20fc4fd09a5085610a890911ca4e0431488ca883b011c2bb4215a19e23e420e8215046219246e696a711d2107c3a588c321ea239220fc8e911fe01bc025807311de147427791bc883b1924867804700e20b74a754419817e061a08cc11920a605fa206cfe5089e47821fcd3fd0e250fbe3678bd887d73e0c7b382a51ec10f463b68f1886bb0f54b1c86fa846b0d746758235295232f211acbf707d632bc1f78b8715da05bc1ae8ceb046a02b420987070176060c31c83d11e7d0d761ae8ced07d632bc1fc8c5b297633441f78b8702ee0db409787b922090fe61ae8ced07f22e1c39a8cd1267233941188e2b19910fe61f58caf06e20fac65782e92ad62bb21aecaed07d632bc1ae83f887d70fac62d8aed081a031c9d98aed00022e1c063932d19d90faeb528ceb15da10340008b87018e4ea4676848907d51036b528aed00022e1c11a89bf081a631499c8cc919a233941df841918b652fcaf18301002e49dc9da812f219110665c38cc9017e6314668933919ca0efc31e960a881b2bb40008b87046a33b40b884b518b64eb49d243f980024f1c1f543f38ab2118a1f7c00115d90fae9fc8b8687cf1384343847930fe54521ebc54b228907f62a194bb03f90f4e8a29013220909261a98aaf153a09240d243c381de36ca1d2c9b72fde2baa1afc0150316405216ac83d115a4b12119c445083d076626d84cf2ad100de01b8bc5154a04e606393b2806f2a945ac8037013604e45e183650d46534c44e87cb03b22ef43ea8b8083b32d64552813917860d9404d86a329a6225c93e835f16b22a9409c8bc306ca026c35194d3113e501c1198b910c5a0c4c325828126320b74a3b82c51a5e618411785bd0b462efa09cc2332d4a2e4201bc01516b22f0c3148aa506ca07645de8139006d076655281d916b22f0c1b28233172251cc44f8e75074a0b545da43a58e16140442d8315022a131c9e88b8085ab50d45e14139954a185c09c9671073e08642068b9e83b32d6455281d905aa2ef409c8c3504322db4364827506f2190c39688ad0f6a4a9cb388b9e85ab2a945ac81d9002a1c9c16a889f1cea2e04ae085bd11ae15021afd3a516d90b56a398bc284672d641198bc3154a0d64bf1940b11462042119c015113107661af8b80835b03c455241a39d26048a0c3c04b1fbe01247da83111ff503b62c18f6c801f003c0d681d923d5025ebdb8078810b169cb1c40798d661072007c0851fce17240428fe701da478c007912903463da407080971a9e01e48f28187215605140d381ad021206344738413116a477c0abcdc92e6103b60d180971a9e01e48f281872156003c89481a701da43cc4fe86b5095e12cca8f91de81db02140764097810a3f9c0ab80970f4601e48f2800f2252061c8558145034e47a4b8891e301d25e620abc7a3001e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1bd809b15ce575400588a9279a4ad455e4007800e2be4393843f0195001e19780070dbe032c1ba81a700160c6459186c70e5e22a495693cd066a2af2065c037035a032c25e8b37024e1b540968af908f21acc25c836f026504b657381ad025a0a04325870b024e1b543598501062a0bac11c82dd14220b12099c037019612f459b81ad162e1904364872d115650dc093823911722cc2096c2e5006e032c25e8b370d92049c0d68b170c82069409f85290e5a22aca1b957f0071049e01b81ad01962c5c25e8b37095e002c04d86bd06ae65949ac8af9115622a4584943710864f3457397ef12aa16f41f6812728e624141a884771806224c09f95cc819706b49d98b3708f2032c0d2813f02662cc411883cd0daa1acc42d88d7097204b21e6c00b01361a8c6b48d97115216f42df93cd297a049a099c1ad27662cdc065813f08f21b2436d8ae7026622aca1b88430472026cae6969512a908e62e988d682674ecc59b813f0d9263b458b40cb8b7600dc0d693b3166e192c98c82811bc20b7406580c9058a12b4c6e965d079a08e40998d92895b2c5c320835f00162af466d86292f46026c4e984ac8b7706b42dd809b0daa0e3c3598479124e23cc46b89a30bca3f3a2ddd3b324f10c6604d86d5071e1acc23c892722c6235c4d1832b0b7a2cc418c8e90887f2cdc1bd81a706be2b9c17285bb034a192c16e9319096a30d4b2f8631157a02cc299843e8b770dec36485292b7622aca1b8747007255fc5914529845e08c4a328b3085ef1b4c2e99486824f35fc584406583fe1352005c35f16690026020825305ee2f5c00580650ef2002409341df8d4614a4a0685bd0b721b0427786e90e1e22745ec882503bd14a6351888926f24f3429493ee8b73189c3108b13287e2cfa2a9c4530aa62b0c31482790e2a227c99c8b1d30ae2d022a9c6a30e26225c96e8553035a561455e455391421d2444b92dd113a210c35186c109de503437485bd063a154ca2c81a48aa70b74a0e85530ccd114e57b85b9165a16ec59585d116521a8c2298abb0c5209e4a69889f12a62c5436b85c88ba316e46e68b2c88a716ec2298b2a8b93615c59345b98b722cac57b85c9164a1aa44478aba8b932bdc2e485dd265d172631685c910da06922e4cc1d157516ee0c585ba82f7253c0bd45bb965a16e63ef8015165116de2b2817c8b4f005411a454da44a41d40ce8f9c860b0a2cc2341df860a4f9202dc05b18ce153463281a500022d940ef84ef141d016e627805b18c6169c5b2854d18ca077c2058547034a05c4b62883d280e4ce43fe8cc325d216e463745a78e36069202dc5490a9a069402d81a529a22d922a6c5b703d3318c2d38c6f0b76319c2e4854d034a07a40008b648a9b077ccb288af0e924b442a645c98b4e064463745bb8b4e5a1c63745b9a97231a22d3c5a70b6f5a9c63845a7834a169cb3393c68b4f077ccb28c6283bf020c0ef454d8a6231820efcc6d03be14441d6c371043e161a0fecd1b0349077e63683ad002a31bc0fe8c7116ca48fc9fc88a9279a077c9ae8c68875b2d940fe83ad18e107f663181fd18ce287cc628b6518ca53bc2de85d314521ff20fec5490da21c24ad0817f18d207f463786210d52153429d96a918c91536359853f08f2139628088d722c6268c1d8854d09c907f6ad0854929521ea463087fd12f2319429d81fc8b4714dc26a459385fe2de22c7c2551c3d161e22f856e8b0b0b7410f866686370c6c286951c8af714e426a45799622062c58945778d4e1af4b66454b869e0d241c1831a8a4f174c36994ec881b09245568119155e2a5c31493811541092654b8a9b2d4a2a74173811904924d2c08c80152215077e0ef85410daa103228dc6d506b9146635185ec8233146c5558519154604642de8aa103162ab44a986d715362a5c554832306c217f228dc51915460464550818b155a4fc42de883d2712501c450888526ba2aa42e88aa68a33062c55686d915424bb40d28c43152d0d7635991630af2129a08cc9531542046434086d10db21b5c5558aa315520efc1ae8a9f287e2a9c96a8a6d24ba13bc17d83f3006d0d760c58aad0da22aac35186d9296a2a8a08cd53f1552568c55181190da21acc1ae93cf15410466ad18aa32a7e2aa455083bf0232496c93892ab17e24b5208ccaa315522a84b1c93ce8033006408c43f380320fca26ec01909b9118e00c846289ab006426a40238032008a224c0190891005e00c801688bf006422f417d803205f2177c01905dd05ee00c817a80230064008450d803230a2270c0190bb1136e00c89c689a7006428644cf8032146a0c2c0190309131e00c8d5a89770064307447f80321782221c019319d10ae00c92ea883f0064972441d80323cca206c0190b25087e00c821e86e3006428c43598032209a186c0190d2d0c0600c8a84842f0064b3641898032252a0c3c019106d060600c866882ff0064603411d80323aa205ac0191d0d029600c8ce08113006423f4073803239a2038c01919c501be00c887280db0064731402b803200aa026c0190111012e00c8956809302940c04047823a066200ec1bb20f9006618082170032157c2b2926c80330c0410b8019003715742b1926c8033085c18089bb0032156400d40198602006406a804d114a012c8e08577099d006e026804909c2011c2f18527142d) (q (ReplayFast.packedGroup 6 0x42a046d2230926041ca3d849d2442127c7bd8103244a009c85c9135028a3b1408689ff1fe602340a88133243206cc8e780ff0cba01a490e83f1052e21e423786310cae0ad41a283b682a3009c85c81bd2432148c99c84a1243a01a4cca8311235504ce9128103018d041e0819225004e041c4ff80071a8e046e0008036820f040c0c7800682074894231922281f3547c90d40e381c20cd47bd4027804e489205bd03121fd017ecee9030808b158c911402780be072c4b4805f0396009c0228f7b01b203940718ff3243e473c15f855f02e6150a013c0271ef6011602f80f92445009e05b91f124420554099810721fe017c0ac81cb008a487426c811b2f3e22fc013810320a2588c90f826d082e486c18c80af2e35011605b91f1244205541ef802f008a05449f58779026643fc02f81cb2c32565c8284151826643fc0478107016e47c402f815904ae096c05791cf244e01ec05a921e8267155402f40b780be072c76283b10d1202dc08381130c6e587c1a3410780be072cacb905121fe07b481880f981ea28e205bc0b71fe6017c0e5840d243206e42aa90fe816f017c0778a39244501ee3b2921a80bf44d40a8805f016e041c910947b071262d487f92191c7603e471d81531fe6024c0d991cf04d603fc03d814105460aacbed91aa820f041c0ea8968820f5cdc87f91351fe606acb9b90ff226a07bc9118fd70926414207cc1d5081902de05b80f9034e25a207cc0b72e6e43fc07c9051020e44d40f781512e4503e602f96d8816f054419b40afa3e2094c099405fa26a07bc0a884af09921364910921d02a601141ef85af20a200c405b80f91ef602bc02f805282670c848bc40afa4420f7c022913502a651ec0999135244251ec8f8905102a6003c057825711e25f3c3bc961921fd04ce8f890510062488432e92273102096cae940f9816e47c42d790510062132491084d9243a0f7c022913502a612bc0f7815101f251ecbc792231fe65f1487f81070356403c8e7865d3102513a07cd05124420f7c89a84af2e562afc0818107034e57b487f40b782660cfc05b911b21fd02de05b85af20a2132491084d9243a0f7c25781510b0102de099815b0b5e4144264922109b248741ef8045226a07bc0a8947b01f2488c0c484372f8a489c87f8107016e003c12c9930816f056c07c8189244e414405b858f22f10cfe09984c92442136490e83df226a054c25781ef02a23b140d381d103aa43fc90c8ff3157e488c049947b086e06cc21291ce8267056c2d790510992488426c921d07be011489a8153095e07bc0a8833f034e07440ea90ff24323fcc9d78abf020e06cca3d91cf026602d490d92270346387c2e3944e867f13240a89135067e51eca7a90ff081a06aca138ff3003e5e2219fc15109920cde911817d000d0a9ea3d99dd244507be07080db1ef65e3c7f941518b5e0cfc1d481d12235046e1f4811b2c46487a057cff3226a47c400781ef034e06ac6a3922521fe02bc8d582a702265cb4910802f009e095c89a815101ce3d444bb921c815f044cb969221226a003c04680ab005e095c0738f51243a1fb43af80af1166641411341ef811a02ac007815101ce07bc0a087a305460a9c6a791ab015e1d8c4594069829212cc90d922707c200bc0208337239e0d7c49496dd0fde1fac3fd916f0b3a167c2e291ab06ae01a21afc041244e486c2598149066e473c27583e1005e0d7c3fd882d09ee62042e3874301c20e1489a435f866e473c1f0802f22de16742cf85bf0b8646acae98357ae4203647f9433787c200bc07182590e9e1d0cae987f10ff624a42df916e866b03a406d9223243e5c4c7f94321a3e2093412d91ab1516489a18cc0452a3e4872162c58b2dcd046e1ef83e5243a0e5490d4117a44e1684105858d04c63b14081811b022e43fc85c847d045629c4ba997250b3a49ec910921d035e05940d4913484db3d04b0c4211833e06920f8c0cf1695079e21995f483cb069c1cb41afae625904259916e835b13d40f884af02dd066e1ca977b08625c942d682112fe208da099c26b07ee03fc03d40a584da029204bc56333e101c612f807080fb0b148a281332b2e0b1404b8037035a06bc0cd810d025601f4be695ed1e1d06b65ff8f2e83374dccb2f8f84812f0b14acb81330dbe00dc003819b012e0c642499145005e079c0f29373246a4c248fc8321035a095c12691d523660aec40c432187d23f0491841ad808206b218cd239012f04ccacb82c5006e025c08692d313a1025e086961f0306124c04b834726120a3a04bc4932612025a0cdc007210a066c85b90bf2612124c04b90c0858b653c09942ad8d22109a0d6c12f09f104ce00380c7006e001c09981ad055a0a7cab193bb02b20c8482e42ad806e04cc003965f141a558c9dd81592f2a55520d6d1032cbe4172099d59720de36cc0779102825b0dec1bb8c96824f031c00340cb805a3fe2005c5af094d001e00380cb0349001e0938af9000e2cdc1af800b25e652ec9b285528197001c59b80cb26722cc2065c12715f2032c1568b16824f002c0038b371b9a026c35189530db22c8c36b8b3101962b9c1728323024e06941bb84732fc1049e0038b371b9a026c573832305ca0d7c66d80cb12a61b64591812f00162af431486bb034e0a0416e93d5096a08bc3168317165e0cdc3e840078196) (ReplayFast.packedGroup 6 0x60cbfa956301f65a940078533091e104c90d83e3047a46ac12582d30e9e59144594071806a03b40138071034e53746a3407180d6487c02a8071119a597c7f9808f000214fa038c06b243e44d40748070806b01ac90f80272172015482890ff006a44d40748f38806b43fc035921f00aa41440b38035020e40c407a8794820f43fc01390b900aa4144082814302461dcc3b38789081a07347f992190126042c1b58ee6806b009c01a90b881db009c85c80ed02ce041c0d3813121fe06d4ced8ff28263041c07681672446009c85c97d1243203bc0dd8ff2820f03b40838131038e1032098c0272172015482881050286041c09187730ece03b40b382a300d6487c87f810b1fe603bc6df410b81be3c62083c0ed00aa414408390ff03da40c407a8001012d041e076816700d6487c0e3820501de041c0478ff281db01ac90f8027217201548288105028644d40748f3921fe03b47f98d47011e01bc0008107830655742a040ed804e42e402a9051226a03a4082814301c201bc073c1b12431038602a80d1acbe233205ac0c72e35023e01390b900aa41440828143095e1314098921d0f0a0f741e0406b87fa01ac02f80272172015482880b5226a059c07e8205034e3ca40479218816b01ac87f922333ba3dec02a90511116104c12e408f87fa03f40258027285d017e87f805520a2017c0f6406b80aa02d404780fd00d612bc02a9051004e42e4cf881a71e45030e0618f7a811f01ac25780272172015482881050286023c098877f0f4244d406195071ef5030ebe29222811f009c6a397cf244901ae02a80b500d6030c047922481870ff400a8438816b1e4c023408faf9e009c85c805520a204140a191351a8e038c037406ba44a5f3c01399f3226a351c035922280e3009c85c805501da4142037c209024501ae02a90512f8a14cc7bd841314e641a202ac011020e43fa008c0272172004401ac1b72431004601390b9021201ac047921f01fa038401a80552eba0ff40258011070d0156035808f243e03f4070815f004e42e49109731244a48742af83f1094211bc31884c68023023c90f806b004e42e41fe801100e211d201ac0e700d6023c90f80fd006a3fcc0619222806b009c85c810900d6023c90f8093006a015406c80dd1ef6473c03781e7243501be047921f00d6057c05a92270f02009c85c80d12356042c90e83f100de1062085c59f035d0346035808f243e03f40af8027217201047628fb104be0fc490e8393035e1cfc2ce8207047e0af415b829d2fbd00d60498027217205243c2876d0f020424035808f243e03f40af80411e320a8c08591cf016a489caf2917904ca01341fb83f12436487401a8393035e034439f859d2356081c11f410b804e42e40a4876d00d6023c90f80fd02be0104ba091ab0aae489c1f682592e3e376c90d8b5b1ef5023e070810721fe023c06b806b01f6003c0778ff301ea3dec017898124420fa40858081089e48741e78029004e42e40da807f02663c64ba082a3047a46aa099c06b011e03d47bd80e1020e43fc06b80fb001e03bc7f9802f130248841f4810b089e4874a8f921b082e02041e783910ed61fcc3b4410b804e42e40da81092e7e1dac3c197d92e620964125921d01ff489c98991aa811f26040359223011e055a061c1512449023e91083e9004e42e402080ff029204cc7bd964d0efe1d9c480886901ca041c87f808f24460424070806b036a030cba18695243a4894258951f02b6042c0b0921a826703fc035922324420fa401390b90292041c87f810901c2010424e921b006a597c7f981b50126037c0998a590e861d4490e87850ece21a434a80c3244a12c40ad810b02c3489c27792190b9a172c187857f10dd056e035815f004e42e41fa873d138211d207fd2232442041c87f806b02be009c85c8247093a486c07f92271c2a48740998157a44a3fcc0a8c1cd1b5904ce0da842c822f0ce4913410b87e603c46d64107b29e01aa070c06b329e0382081c565294d0386912806b0206038490e922309ae01ac0af8ec50895038687f80e124360e4c01390b90212260491083e5029212bc03581070d2a224c0d787810f0a1e1c3f887ff106a1da41d38a2309ee104c2df845b244e487c07e98b0820f01ac01390b9034e06d46d980ef1fe5040e2ac922280d701ac073c981244101ae035921b01c31274911408d81e200da035c4eb226a038c0358027217205141f2808d239e03dc07080e723e20584081856903124874a3d84b3072637f44f390ff08265882081d22701ff095412791792daa46aa073c06b01ee3b1412d8253049a489c8bc91ab04164c941e28226811b44d407380e104ae02348f840e189d601ac08182a7004e42e489a814500825c7c41987a707ca06b40d396111a8d023612c8251049645e48d5811729c501ae01390b9226a05147bd80e12446124c24e922124360f94083947b011a43fc0c781090352042c07f806b02ae4872035c00f094201ac12c824b244e16b48d5406b804e01ac85c40ff8216488c249810728f6488424e921b07ca44d47bd80e10206009c85c8145008203fc09984b3243a0fc432e83cf088611bc913839123e2104c12d8f1a8267042c7bd808d21fe023c89a8027217206a4084818f126a1e043c58179065e114a085cf7b011a43fc89a8027217206a40c780e1028a))) (q (ReplayFast.packedGroup 6 0x1554aaa801f022a03341a491a521f63fbc19882ab00b5030e1c28383015e02d405b840f216902de73892f72da24ce4883821a816b0e0c00c80af014a0e1405a82f922e65b549ef91a5004a0c44aaa90b4816b0e0c1c280b70e4e02d449c96d1278a4f7cbd39173052a3dd205bc385070602dc02390b50622469415d8fef03762e2ca5f955d018e09247d440af85ba02ba05bc5552be64f14a5d80b5816a0dec1b68cb2816b2de41b78b8a815f029405782f5008902be1838309070602bcb6886af1ce202dc1bb80b5171502de62f80b5abba155485140af815e0dac1b68b62815f016c1bb8b78814b02948308385060e4132052d03b014a011c05a80af20c102d607d81590f2902beb6a8383004e02942aa902306620e148269955069640d41798ade814b418480b838523250276aa1809c81430e0c38f4085a872430a03dd1fd246e1b8c9204047808e653c1c182010256043c1a4973900e3115c0134047808e0e0c037d73900cd011e16f84490a1e0e0c16e820103fe03ecb688047014a12941f9955f044a01ac426854d2639011e1c294c107065b4416f84490a1e0804112811d01220d1c02393be80d75e9c838406986920bb4aaa406788ae006202fd1050326418202acf89033a4182029c1a506ee1032023c3f3241a4c048918234808b0e0c00c4011acbe4444008923a808305d43ed4011a0d6186c7cd8195002216bc86c838103e500d620089c0806303bc0af812b003e0bb4aec80cc8033006401380e32269009e00c8ec5004e3fcc06f80d901ba487c7bd91cf2446195c1aa4027acbe00647bd80e5243e3b1491281cd0abe4eec1cb4019808a152401390b900aa4144082814300be00d4910802721720064259921d095e011c90f83e900aa41440a1803100823b143bc93eb00a647c42ba824d04ae096c8bc91ab239e489c10585ad13ae02141629277056e08da029c0272172010402a90510062050c01a9221008e487c1f4877927d60064259921d095e0114a3d8385001e096412580fe803300d491080191fe6009c85c805520a2041403380530ee5019e01390b900aa41440a18105008a152402fd225018e048a029c77f00e21a52023d2250032009c85c805520a204140a18053226a351c023806e80a701142a48053243a0fc401a9221004e42e402a9051020a050c0208ec501fa11bc209805f095e13b4a8f83cf09424c4490d83910c8e166478d83a3009a1fac0b2877d23e2049412d946d05fa489a02fc053243a0fc4022854901fa11bc20980191fe6009c85c805520a204140a1805f1e46048c0da877921fe1d84bce80c280bf01142a480fd004e42e402a9051020a050c020806700be02d40e398cb23e2095c12d91cf0cba489a029c019008a152401a9221004e42e402a9051020a050c02083df0966489405a806901fa014c90d80c7006a488401390b909660f7c02a9051020a050ca2796530346104c2e398b1244d01a602a9051004e42e46a380471e45006600c922480a70fdc0504019808a152401a922100aa414401390b91d8a00641ec83e909da487c03381e51e450066022803500a64874034921f28f60734035809f1426060c9b8801929c101ae87f80ef004e42e402a9051310657c4b08808b1ef640c403d806b0e2e028612380af02ca0132035c2a3004e42e402a9051028600c402083fb244e23148e78385057611d2034c0352442009c85c84b30a923b14be790ff00d60734b0883971ef60fdc1ff806880d701548288027217244d402380b680a7011401a805520a2009c85c805300d6028489a947b2f9e43fc05bc1a91e45028602280530a923b14077978b039a2384c4194711ef657c487f80a1016e0fc41cb40b7804e42e402a9051020a050c0208ec5243e488c05b8513046e10ec6f885890b22045cb8d40b7804e42e402a90510286486c20b826c80d7014c2a480352442009c85c805520a204140a184af2a3e486c09187790ec21fd4035921f28f65e2c0e698831ef6022cbb4406b81e60fc4bc6846f0722104c3b44053806a01ac05b947a808b0154022922500a6034405bc05520a25e2c47080b680d75f3c02f4053804e3fcc85c807100aa014c02284af244a01ac0b783f303da023ebd3897080d701540138d470332118c0b74053808a00d4910802721720154828810500ce014c449808f034e0154070965f244a03bc4b885593195014e0228067006a488401390b900aa41440a180310082014c8f880352442009c85c805520a2050c27a882f0eea0c7c2264067806a488402a83e907ca0fb41ef921f2436489c90e80470a1a47c401390b91d8a0c2c0cd91aa808b011401a9221004e42e402a9051020a3b14b9583e907ca0fb41ef921f2436489c90e819b23560c4490c4045806a488401390b900aa41440828143008212bc259921d02461de4022971f01f1011601390b900aa4144082814302461df441a8035244212cc90e806709f601140359134811f3fcc038c1bb243101ae19291f1070a023a022c02721720154828810500d65c8a01ac027217201548288105006a1524022913501c601c4b918035008a01540cc83f32449023e007824b04b209448d59227029645e2038c045226a01ae01380e7217101160228035a44a01ac90f802721720154828814300620104076803500e2059c50981c733de3fcc06f92232fa2) (q (ReplayFast.packedGroup 6 0x2aea070c6a30a325aa42de943f2335037e6e680c300e214c4a258ac7120e59c459f947301a3234402340c380e22ad45818af50186373457f40c38c521a8cb5480b7ad4e114a03ec27906b605dc977879b06764e2433888a1149901c6038807d016e2ad43148930816f030c03e80b715724e04b38919a816f030cb38807d0c5202dc9c08b18816f1b2435495fb2b3202dc09f40c380fa1b2406190af15861a8c94c936702da18c406882810c960c3455c8121069903460d2813f274a57ec456919b280e50fcc9985bd12cd030e364807d0c52030c0d2813f274a22a49e695a50cda1a8c946840b1639030e038807d0c5224c49c08b1d0d9201f43519599016f05b482c40aba61a2c7203ec0710a622c0405580b7050201f45a386bd0c62192c1d7830d080a0ed4aa5407d8a6201c4580807d016f14c40d280b71656657c58f40b78a6201c456280ab01862d1c580870b062a0bac61c80b681874ee4455884301865fbc02340c38a6216f4a1f80b7967a18941398b1e816b255402340ab827e14c40558b4700e22c0414086310c960c3458f834f02da10f2055c53100e22c0409f807d8c621c2c298864b061a2c7c18a810080e314c40388ac531ea14c4197845680e30cbc298807100fa0d6c6e8407d86de0ba436485ea80e319041978c1525b242bc45493cd2ce2378a023c0470b4e019e0368066808f01b456f804715e22b8c577938b27022b843108ae92ce201c2036c07d01560694571804715e25a9457783af00da0484a70407d95c22b8c0238af1271601f2055cae3008e2bc4b528aef01564e2c57040ab95c6011c57896a515de0b549c094070c422ba4b38823532ca22aca1f9933108616f41d2407dad4a2bba005c00b10b501c617f823480cf011c1e38af0808f5a9c57286cf008e2b8c03381a525da1b4436b823509362baa033d6a715ca2b8c99c879f15d5011e02386490e96001a023cae3081a5a9c5728dcd046a011c51490f50b7a16fc1188ae931760692032c50700c9011e99c8aea80870804101800908fe199a01dc4130076078c023803b03c6186c39080010085011ec078a3511c5010613c80910b4a09f201dc03b008e02b400091112d4a0102023d157329e00ec055804706ce25c2023c0010305010e1b381828077104c6c7915680670da40334027960600ec5a240039b9a000c00a836900e1000e05b8631008e009c16f800905ba0e3c03e80710066195c32e841f00060b342e08702806701f4000800905c20b7c0138043000e00cc29e805f130d01f605a803300120b8416f80270086150402382dd0186124c4c38037025a01f2061c2e100120b7c01380430066011c05b854105ba034c05a806901860e3c02f803f0e0610a422e40c3aa8600b41a1829f081a127452340b585c20b7c013865d016902de023800905c20b7c013804320c902d602f8702800b036c00240af9a664c7a03ac00100e9029634482ac81431a9c1d0409186a61042042c3f30a65018e040806280e715842db406980d20e1a038c02700d300241c4404785c20b7c023805f8a2a145c02640478012009c381865d1e7a196432a82e105be010c019838f05ba0ccc00380f102de04b403e9138808701cc0be81f90e05009e170804b0bca010c048837f004e0d1c3488450804f0dfc013404385c2012c2f2832b06fe00cc1c782df05ba0054004811d0602196c32b83f7059a010c3598451086a053c98481d714fa15147d49224808711440a7869126120d22019c2df05c2005436a84d322c60dfc025832b0bca10acbd0868900660fc44da801908ae0d2473e94f480671b5417082df09a6458c195842b0d120b7402598dd25ee1794bd0837f28d626ac06a84af002a00240488347008e00cc1d983d728f6512c198837903d100ce36f829926ca483c898921122ea469c90b815301d200cc12a80432bed011e02394f50a86138a023c00108ae51ec0034027802a019a004c383008e03ec004815f040a3e8c050838300e1009620a9440801302941c18385004e009402f84150aaa00240c990ef060e43ea004c009070a009402f84150aaa0e0c0138069010a4f1409f96a5263d0216aaf81c72bb901a61c1802500d2009a02fc0250706009c00499550002017c1a3806980d20b741e4405f84260b747384025801200940e3923e804b00940528383004e0e148fe82f50012069c023805f00aa430c11484af00d214f491f40698316115a02ac1cb247d00960528383004e0e148fe82f5001203ecb688001004a51042aa907127be602c559402587066554b6a834b038e5e9c4264009814a0e0c1c280af004a5b44022802723fa40cc861944132aa39c415d96d506963fec8c397a71f120154c0580d9001101162aa8068804b0b7405080af070a47f41c18019008a02bc052808505ea0094659933925ee55e43fe402585ea2de40f186c927f222bc3ce8025236e0c2c0df80bf19490096167822f0ec639c49a29187004a081c13a95550446430cb0e8bf2810b029417a814d008a02bc07d80b7010a1d8c7389187004a094caaa90c3016a1dec3ee832705fe512a042c2f5029a46dc042824d0aaa5554882801f12de03343bd8ffb0fba0c9c17f8b8b017e333205bd33925ee46dc1188ce704f62e1205ac85911ed011605081fd0089028635b80a0815f0e0c07d8385015e02d405b80190186) (ReplayFast.packedGroup 6 0x7dc0fd81a7023e01ac70e828d00a2071c080977101165b548c390971fa643ac29082a901ba0f443c64101adaa522a028c00f0522047c8a88f1729163e24154820b034a0144b6d40a7807a018c39a81f7073207340fd800103ee0134133805500124544459806b958e01ac561403d80c601540fd80a7039a01a401e804a814f1b54031801903fe00240fb81fb00d20ca4000810109a6047c0538121002a03ca090cefb23160bc417c907280c70e048b1806281e701c42994093a4760aa4805406381e6133c04981cd000200240fb81fb023e018cc6e824281e7024c0e680010e6a07ec0fb8009010e07fc003835103c6047c11789c10cce11642378631326a256c31c94a909b604840798b1d163e0abc58c4121969616e44af40f3a33e2d1c59e8b4332ca4da4c4540e588de4f5a049c38100aa34b2031c2c301e63d1202ac1c90012018c161805503960394041406380c6070c0e5838100aa072400481a7001e4034889920d0552024c12b87c081e7155ca1540898c1a636a031c1cb01e6018c07980550386072c00481fb011208f4130806881131d8c83d82850fd1018ea9f956500d1014664a861900a2193c10686db079603e4031808909bd03ce03481c9038600240fb93c50586098401980150659034ea3b80f30626034a072c9df1fba0a947f2406b80d600241c0871f0c5e0c6c96482ff013101ae0728009000e078c1c0800f0032048403f824704ce011c3538457015201aca458f1d11922b1435e95370a9e154427884f32879048636f93dc81cb1c9c037c20303fe1034037931d02460e0400493c5024203c4072406f8702006403796d1008e02a483082f927ce461a037c38100dd049683082f9230d048e1bd82928243606c9e2411f8586084208ec1870ccd046e26183d2822f565c47141138226000411a811b030604ec08b852d2221045e00081170469046eb528116822708d400080c70226045e5e88363233e2eba089d6a5021f060c09d9112813b027414d4107ab2e556a07bc16501ed041644e88ab252d040e04e87028203000402340ff8012003a07cc28307760b0416440f781ee5e9c07b994f0702000408080f901ee653c1c080fe81f300249d9866704de03dcca7838101f20cb2080c10312e103e600a80f9003103fe06383f312e103e603a898d06f634ca07bc0f701de0e0407c80190002115c022917b00e903de07b80f90702000422b8075008a4f0c8bd40f98702000400a832d2e72558a07bc381003103c603f846081db08f499487be81cb0024b68823d04820a049e297ab1929038e86b91bf06164822054d3090dcd029e113820b0b664bec80193968093012407284dd018d012616f800901ca031c071856f023a000432d84672fbe195c0248009015237641bf8e1102d6044c05382328093002407280c701c615bc23582e108860e2416f800901ca031c071856f023a04a4b4380010cae119cbef865b06d21c2c024861a81cb49b4071c0ed01ca00240718d0481db002407197c7137a039607280010012124c0be803701c6261c00480e301da67747ce9113031a4562076c0ed00023842076c009092605f4072811b0012038c24989870cb6195c0868001009103a640c89ec81cb03940d382dd01c6206400489ec81cb0024071829f034e0b7499d40e387e6031a070c0030719034600080d1094a037e2ae926c81a3129406881670012003cab193bb294e24ec10b84ab088235444b886b9070208b49059073050e3e6a068c4a70a22299c211409d86e2161c236846b0095008e288802280b30164563807103222b1455c80d102fe1ae41dc92b71586027400380e1157611e4107813481a301c402c8ac703222b140e086a923362ae4b5480e2813b192438495a7323e03dc04e405981a201c406f81c1157259c456186bd32662b04a1f85bd0d46659402c88ab1576210c23c952a81bf01c42be80df32c62b148cd93811571037e55c86411586659c45493cd26ba2b14b5290ae81a352a4562407d829a5362038c0d1008e1aac038853101be07c444b93bd00fa2cb423993ef0bf25a6a03ec07101be01f40688047158e27a429881f101ca2d2444e87cb0d561c2c18a82e305d630e459f87af04420e7c181811f2e51039644e88430f9603943ea8b3e81cb28aca1f40df81a2011c29580071b9a039406f40e78126054c0a040e5a56a1aac07289530d761b642228b2881cb4ad444e87cb06c214ac00380e50faa028410c92b72d4e2c92072c89d1086268206fcac312a61b6436b8abb26c22b0423989550ae62802068c0710a622d2c0688dcd168d03462988071169601f4295800701be034429f93b281a314c406840df81be139c59540df963e1b04277920726722d0a03ec0710a56001c298807d1696037c22980e5168e1b042778b1f27e2481c619883b16860ef4421993330ba2cf42de86a528190396038853100fa2d2c36880df08a62b1458f840b27e220f4b388b3d25da65cc0d240df8a6201f4068c0712d4e2d2a061d3fb26b6500a03ec0710a62030c06f807d120e512c5638b49164218a413c95df0816227cc218b453266034459f407d81be030c072862906b601f4229847301ce1a8caef86c105d253ea073c4531d3a2c7203ec07d081a0d6cc2d81a501ce310c58e40e7b0b6069435183f881cb037c295800715862ae407080e3ad4e)))) (q (q (ReplayFast.packedGroup 6 0x228404b8cfb02fe4d7467b409788e6525441d88250a32581c47586ac81132e340428a7b15e500d601a808102be0224101851c8113124c24c80891df6058a044c0350a22124c0fd86d1084500d624b80350ac6159c0448d51088200242ae809702be47bc333804d04d2495c55b4089812e00d40ff840d300e15745ff9611003900d601a800902be022406c975d0149036638480de811336cc04b800901b203ec3858f010926073404483c91d95036606c8db3012e121c01a800902be14747c7848b000e13ac0f18fdb222a05ec229854f108e21149bc927d32da04a40ef8b4881f700d40af80df80d2044409540d9806a5d741fe804b00d100d604b83811b66251c24981cd038e002408f8035001e402c91d926f2222482c12d93a6814b047433040978002025c06f99f08023061c0af8efb22220044933804f201657d47cd802f01b2029411580f7241605540bc807f01fa03ec931800f07d2095c9f587430f0a1d9c2d790d9139e292c08497310216496415185b1048505e6008900b1f3603640178009031201540bc41898022499c9058155009e003c5258257273649bc1f686e328521524063926c830f0b444714179ab2e41aa0bbc0f700dd05d6140954682e35b4411e900902e2427c18390b282e306eca0d4023880205a40264015802a008a019c015006501d600a807482df00541ed416b802a15b20b2c015255102be00a80ae82c30054658415b802a3ea20acc0152575055e00a915e82a700545dc4151802a32320a7c0151ac5053600a8bb0829700545ba4149802a2d1a0a0c01517a104ee00a8ac4827300545954137802a2c0209ac015168504ce00a8b1e82630054588412d802a2f52094c0151695048e00a8d7c824300545cb4115802a2f3a089c0151b09043e00a8b88820300545d140f9802a33f2079c01516bd03ae00a8bca81cb005459e4085802a14ca038c01500e2021206ec2611b6d00d60b3803481b7005487840bba96257c42b740578022272200bc015002e14dc02b80bb01b61554bd5911881b7036c892986513fe29fa06dd6110929030e1a884bf267902ee00a853700ae05b429a80c317aa2ec405d843d17a1030e29a85371092030c9b39389114256245be80d532ca044a061cbb3081614949c488a12bf22d8202bc0150186015c00b90d901ba005425780c3002e015c86c911102120044805854922ae036cb7d81452ef103768888109095e15242af855d24c6499c1f488928187005402b80170022273a02bc015002e636400a8537002e045c0ac8009001e157c26c84c9095e152410180c30dbe03dc931870301d61384933920b0022132c02b825702aa013c27c40c3802a005c29b81170a6a157c101815909b2565c09b9263003e0454c419259201641ac2278fe90a0502ee00a80170daa3bec1ae40a7807a558a00ad6870029016602c8ab6812b02547df40a388e61b042b994c711d5014615c94b100a25e2204acacd2d02503a048c8430f965fbc82480a08053199c1fa85ad04c65df416580290b51022e137841a80cf07fc2bd406386fe5db200ec23b220600747dd403b890242ca013c0f3002b00540008066802b019cb52818301160054b528063004e52a405140158076018cb5280270122164c19180c7004e104c3938015038a02b490683ab1f39024601393f911524de49608067a9525a94013803b002a078201dc6b700764b9c01d863300c6009c35e80470d4e10240358067081a229c55a862b10960694c7882dd27ae173c00784590ffa18ec9c888ad10160c149404067804e018c35e8067008e1a9c0358409007618cc2098015215e18ac42581a531e20b7432585df0b9e62f4072406b8cf219ec63d4067a97200ee03180270d7a5a94033862f008e500438f807306a24f5c0d2803b117a2bea01dc6430d7a188c0358ab915ea102401d406b8c46190c203806b117a2ad2035c57104ea1d5c39187f9059e1e3a033c0270e4e5a9400a9171004e018c35e96a5000e011c353806b0c4615c438f8351002a1904203996508b63b7c4a488ad09e620544288455012a42bc0338275028101ae57d81c116320b9c16a862b04f2190410e8c7a80cf018c0138015215e4fe43e387d4807709e42b886bd2725009e01d80a700d6104cb528063002a1adc31796872d462c0c0338ac706a21a9c173862b04f21024061840d012202ec2299925004e2d142de857331e2069431f9340817718aca518823107a15cc3da81a0804f005403196a500d6029c01d862f2d0e019c56396a306a22c0c173840904f2030c206809108266494b5280a7007618bc0358413004e0694c78864b05ba4f5c2ef98cc81232c0c17386a708262cfc2b8882308a600f452885bd32465f72020d437062d00ee035803b01ba029c03584132d4a348c35b8001006e18bc0248cdd325a30ec9528041012209e405d8d910fca18e40ee40ddad4a00042a48183014e119427440a7814e04e40c540a780d6062c01dc52d0075022e0b884e880d701ac0c59687027101aea5496870e1a15e406380012d4a11ea031d4a92d4a00540318ac315fe2c3c0c58b492d0e102411a842f0f9a1f3c3f2940b271201ac45894a316764e742298809168101ae73a99092b82644c0d24063ad4a0054b4380c70002043a028c64b01f100f603180690002029c01e806300320024007873500aa) (q (ReplayFast.packedGroup 6 0x484047812d06de01a41a880f32fc6502c458939d05ee045201fc511007700ec8b1803b00962174047812d06de0de4090814b0e160a0403c8faf062900ee025885d011e04b41d6803b2d320dbc1bc8121029600fca708faf0a8228f203cc00327a900fe025808f025a00ec1bc814b06de0484140885d06fe4f54c0b96da8077012c034810f051e5edc3818153011e04b41d6885d06de0de4090814b05020d3c07993b501c20024ca797a7007e01e495589f1007627ac1848a328097012c04b97a10e06103407b86b30132161c0be99068133023c93f88d7012f1794025c10f10ba0454025916302a6023c09686c50e064e7445582e508e63ab42ee80ea8097023c096885d022a043c172804b012e0264455943711710266047812d10ba4e7408a40978b7a023c096885d022a18ec0a996b9115a501c442808a8097235c0a9804b0656217408a808f025a040c0c0803708d20404045939d102e21ea047d6a7002214fc012840d030605bc889408b8132023c04b808b004a08e42a1913e811f053404b80251766023c2064099974e026404b814d004a5abc5d94099829a1aac5be4097971e053404b8bb32b1a103204bc09916d2053404b809b0d521a8c5d5817f175d026e5c783f90299025e5c784ff0299022e0458011012e140a045c0c101aa2e6c5d3852701162eb44be8bb2813319440104097975e00445d9814d16fa025c5b4864306f215dc5aa4097975e2df419180c5029a12d43168b5514c22eaa047cbaf0d461af408288430f962df41b180a12fde08642de8b552f821f545d5408d813e4eda045c511013902268da9154810f50fc16b813480df01a4037838a802b07fc10f801481031aac046405b826e02240038af501022c0c9c5808700b50206040808981122c0c09b808b15fe026404786a9012d026609b8621012f05fc57d408f95ea023c0448b0301162bfc3688709013204dcb4f96a908e2114c27295a0811f022c57f8af501122c0c09b817f2b422bec29d86210d525aa4229408b95ea02245818137012e02da044c08b15fe1af4044408b8112026435d86c70d8a114c3fe8501118d022609b8af50c821cac45493cd26fa569455a408781822bfc35e8af5311a22b420598e5034a2ad409b862904ea65ccc218afb32661ff2040c011000d01ee0ff807a804b00944a94053a6f24f3499f40518b9e0222010c01102e64a12008c011297e646499c870905ba02042da80530abe0144bc4941d210e0084b6d40818022646432893390102021c7118fc280a700443289489267219942cd866704c6421a008d96b318a254c008809b10ce5374af8901c80234ecc1f9923b12a61a049d983f3318a4ce417d80111b9a014c1c695650116067c047925880a70124029401192a61a049d9855d004a1a3c1f984a30c92002408c8183323e0042045c0bb2962022c333409bb18a069c04d80250305023e5b58b71077e2da203fd4f5329a509a015c69d05da0e740154067a2ae2e4c91d40638e4a046a012c0630db20094047831d00d20d0c03f80bf0a72019c0ff8fd5182502fe9d9808f063a018c0348025068601fc36c93b50dae0fccc0b8245149501fe03186d70ca201fa047c02500c61b5c0478651050201fec8c807f302e0362047c06332d61a4436c93b529ba02fc53f8009011e0d1c1c091fd1fde06ec85a408f80c6537436b861132360d0c942811f07e6587c086808e817f537434886d70db2030c0048119017e646c1a1819f00321b840a540bf868e02fcc0b82448187018c3688119018601241c640c3a612639ca46845f30c9009603186d70da21b6434895d91a3a0d241a78739014a646c1f9809b023202fc08b861b2a86639c01240bfabe60e04012409b823657cc8bd406380c6026a047c019011e030a031c0631acd028e03a840c80c7018c03dc001004e49b2031c07b018e011c35582e500c61aec5ec808da97a4ad402c407ba7661b4436b8063018e011c0a4813502660b9435380a280c71b6403d808d184e023436c869132d6306c5ab806317ba02fc1bb8ffb014b05d4a6e834e80c71b64348996b0dae194414094e12bb252fc9da807f07e65fd403182411495023636b8691011a194414095d9014a65acbfa807f01b309043a6407f80fe0b64c2240a5811a01ec09394be811b01ec046809b824e4eca046c6d9011a07d4052996b0e1219249d9991f08ce111c1f980090ade25a44e8408d80f61b6404d808d0136029603d86d9276665ac5d48b7f02a63ddc5b5409b8c5601ec36b86d10db202940038123013635e464390dd0912227a052c1a70c56104c36b86d10db213049d983f3302e0914052811302a2160c0a740a5884202940d281610eb502963158275014a2c9cc578b14814b012405683ea80f71a442a486d70da21b649d980c700f6576498c82dd2f9e011c5948b2715761414191884f164901ee2a493b3018e1b6455d86d10a924ecc06380a50dae1b6435d8b290a920694593823101b20ddc8db9565306a090c6f6807a81b3011c020c32305ca4ad4246889d1e460102052c5490db24ecc063813880b733c4579805b19fe03e48cf80f906ca2ff2044c6470c5a1ae4c4985950ec63bd4284405b814a2e3404481f51b9a33ec3608cf11b8a0efc31e89b310c224dc02d4089b18a0224052c0f90e6a07d42398cf1276614e467a94952712) (ReplayFast.packedGroup 6 0x165c1178ab900822c72016c033004a00e45a2802d169200ecc4d8b3f158e011c057805d113a1f2c3ea4039805a16745638039167e5f7413b80468073017444b93bd113e02bc019862d0b3a00ec01c81a506260a0420293d510e24dac1a74039958e18a413a98ab164100b60238039168a00b42de85dd167e09dc5634039808e0b9401d989b167e2b1c01c8a60805b011c17286ab0d9a017446b8bd916590086030800f8e16009c28d4005801e0fcc002856f2e6e43648ab8145059e15246e187a30eea58ac03c9072800b008401997cf000a0b3c201808307e6024a010c0132f9e157c1f98066800b5f3c2af83f3000a019c009400580425f3c2af83f303a21524032803b261240fc8938fe3000a429a007c03b001d008600097cf0abe0fccc0e98650026565c53f401f814e004a00ec1a7022e015a00dc5d70baa0132008c02d2b2e004413891130042004a008d23f00360044006802d2226004c00e801f00410076009801d00b500b68898013005a48fa00fc01f050201f200ec37508c90036780801b09aa004c00e808900260074027800c803b011400e801b00e64ac2022c01d2d76006a00ec03302ea579c02f401ba4da009c00e801b2b2e004c14f965f13c1006e00e8033008a00cc00e956327763a8c00d83810102065c04286890a95021625d93bb2ac63a8c0049597020e12a4042843b077209fa00ec013221e017c009801d0786597c8808026810357cc01a407d8aaa6534aaa4079a612653c1c6406f807601ba03ac01314fe597c26892d280d32654845405fa0de076c009403f80760e2a01bc9ed0025008691f81b9201900662a180170a8d004e010803700262e2c5b092b5113a210c3e5801906a200fc5e980a10faa5fbc10c8bcd0b7a5f0201fc03700262e2c35582e5256a0fbc5dd889f1cea1b54280946b17162f344cc95c0803300dc00980190d861032010c649004100e618e82f6806f028c04a8013806e004c0344037821e00fc08080751156210ca1b8013028218c401d809705ca1a9c19197ef0b7a50fc02f80eb006e16fc159811502a6191c77a8663045e034c01c931906f2052a03ac0970d926234045403f881200fc07586230826025c03a860101e601f41bc814b021e02cc98c82210e8a01e47ae407d80ea03cc300803f01d615c401d80970d924a3425b814a80eb023c25a8075029500fe01d80970c5a626c25a8157007d01ee35186ab046901ae339806a80e309ac078406d80760612034c159012d019601d8f4e80c314dc032405f8076637a011c26f004501760678128809313f40244053ab0e014c44b88a9277a4b0a027c49103b101260ff85a2807b04bc09c403b8006012416e8047034a00ccb68802527be00f401d801906f202ba01ec033015201a201ac06900060e32017d6990679007e02a80ef2aaa007c066402b839e0232001c035005e00ac16e8003009200a40d283730c8642bc02e8164806b00bc024805a805f00ac16e800300920b3c1a8806d034a190c364872b115a22ac45487b5279a02040a4813b04ea50c4072862d0d720242015c2dd009200a40158ac7034a310c590402b809204a4014c0250065006e015803d0036002402f81670a02529c102956301de00bc01480c7081a01c488c4029a8563b543338243005216acb9a402f805613242668167007a006ca53820501de017c07a80d701fe013c7ce920d247e499492d900d2b2e00bc12b83dd055201f483a402d836e436a015c02b005a006c0b3820501de558c00480330a7e605c07682c3013900b6015802d0036017c01a9447004e4534019800900f657640e681a50126003a01ac359005b006c04d402b800200ac00d853e805700b4045801b1276027c359956900be00d40b3820501de4eeca5380bb0906123c042802b05ee0f52015c4130116059c00d820501ea03bc06b9563294e002402f839d015a14bc285802b00c2095c05b97f5016203b418591b881770e6c375402d806a00b4241848501a100b601a81670036529c10280ef01ea027cab480bb2ec2558c004805f00565fd407680e30012027c00d893b2ad2059c10280ef2ac600d4a5380f501765d8401597f501da017c247808532ae00b416380bf2a9205c205fc0090e160ac442b402b8036278c247808501961074175802a8177006c0b3820501ea00d49b89100813f060c04f40b7828e050c82540ad801242a47f28215011606ec8ea40a7a47e40340dd90da813f006c0b3820501ea00d4880409da31a069202fc05f002205da02fc16700be03f41fe804d0652017c1fe843901fa059c053804c81335c648bd405f82ce017cada80990ccd017e01e809b03f6017a04dc439001247ba04cc26f02ce589204bc08f025902568cf808a80f302b42064075825a190c01f404b80d205dc1c5403f807e052c047812d06f2004c07981410d7a1cb445587cb286e1034087807502ba1f5408a989b01d500fe024840c8077049400c401380761444009803b021e00fc37c80f30de61bb4385808f025a000c1c699f10512177498c85d301d602540a580db306a409201fc08f00f2012c01f927e80f300ec009808f025a0de40a580030b0a192c98c8667326a4b3a02fc32900bd012e280803a8027004c0a5810f0242023c096815b0d9222f2009c04b021e00ec37886f7024203cc047812d06de004c61a80ea8097))) (q (ReplayFast.packedGroup 5 0xbbc01440078032005400d8011000e00ac01140078032005400d8011001600140039597211100660028017002a006c01780270041005600d80190406080400d80112fea606c93680730029007e00d801e8053006c26a838d00e236da013c3f3003601d400240238036536c0094021803600942a38010803700040024019800a009400c40158cce006ccca400f80aa01f2005c0050002597c88d80078002004c012801900d100160038021001e052400280c1026200a409480d5027211cca509389115e4e742938134800b00840028013005204a40058541002200f49da837b2185002e0138021001e052400280290a86002a007c005004200a409481330c82003c2a19967002222a40b69552801f0084099840b005204a435e8005002604ec00398ed115a22a440a9379002a003c0d2956f32e6116407284fd0086161a007c021005204a409986bd000e63b44568e750816003a00ac0210266102c00280290272151c01696c4801f00cc0028021005204a409d803b263212d402380bd0c5a1ccc07284590f1d001e0028013004200a41bd8128800b00cc01d800703fe0194007951d0cce01cc00a856b000a0d3c17694e3277d0056003803b001e199c22c951d004204cc205801503fe00a40948049054201942ad816901ba0b6c9ea80bd027e1cca007c007002a0194c7385bd0042001c099840b03fe011c01480490272019418e806f06a200ec09d80230b0e116405c813531360b9450280e4800f008401c8149008e00a409486c9000e00ec09d81330c82003c396813f0c964c6461a80bd0192597c07280b300da0884c9a802702623d640f5828b22d5003e01080290252001c0998641007205244568815280e003c02088a500ee0ef4b488130801f008401c800f029101060108135026600a409c816b126e069201cc021005204a436481a7007204e401381330816623445688ab1086010402281a52632416402381d3039e255427583e6808b00840998029025204ec151997301ca01440434041804200a4094988d115e1d244549379115a20542058641000e04ec098862b26de4a4c4a4937d253a01ac42580e68073001c27780391156210c05a4039804200a40949965026500b60b680108043011c355802d2d5e008402386ab005a1b2455d862906c23b1c58a4021806600b4010801300761c9c01c800701aa01040d284b5009601ec30f83512fed010606a802d00260df4ab0935900b218a462180aa80731524013802d00421c9c2a490d08043011c01686c92b3605b4010835106c24f1402c813f1a55008601680210d921aac9a9959b0a3e069c01d84af233e014c31c8643034a) (q (ReplayFast.packedGroup 3 0x155400840018036000400480070006002caa782031325002e01b802502ed00060048007070200140008013002227b400983810056536a004c007000a000400880130006002450980a7000e0014000801100061554004c01301d20e32003c007000600141f98001002e004c031801d12e601d2003c005002e07fc00985590402000c09e800714264462003c20103fe001400b813d0026000c04c8559002600148bd803120d5000e0038009000600d49e280052f8e02a41d440078016001400d80070502003c063801f2f560042005c0070016009400d85428017006c0098281006a01fca6d40078036005400c8011000e) (ReplayFast.packedGroup 2 0xcc0018001000a031c91f40038006000491d400387e648fc000c003001e006c009800700020d0405280090016263a000c0010036001400380c70019003e003803e801753d401a4007800e002600080c70009001e001801b0022004c50980a70036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38354 : (runProg 6 (evenMask 217) (s38354,get4 s38354 0) p38354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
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
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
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
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h45 h46 h47 h64 h78 h86 h90 h91 h95 h96 h103 h106 h109 h120 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s38354 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R (R Z7021 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u96 Z803 96),Z4490,(R Z7720 u47 47),(R u96 Z803 96)⟩,⟨(R u68 Z1864 68),(R Z5106 u86 86),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),Z6146,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3840,Z7189,(R u68 Z170 68)⟩,⟨(R u117 Z1064 117),Z4704,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2125 121),(R Z5265 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),Z6422,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z384,(R Z4042 u78 78),(R (R Z7366 u46 46) u95 95),Z384⟩,⟨Z1312,(R Z4824 u78 78),Z1312,Z1312⟩,⟨(R u106 Z2271 106),(R Z5533 u103 103),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3102,(R (R (R Z6708 u47 47) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4228,(R (R Z7535 u46 46) u95 95),(R (R Z647 u78 78) u109 109)⟩,⟨(R u96 Z1644 96),(R Z4945 u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2576,Z5805,Z2576,Z2576⟩,⟨Z3424,(R Z6851 u95 95),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R Z7064 u46 46),(R u65 Z29 65)⟩,⟨Z882,(R Z4533 u103 103),(R (R Z7762 u64 64) u128 128),Z882⟩,⟨(R Z1949 u46 46),(R (R Z5145 u86 86) u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2758 53),(R Z6218 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3878,Z7225,(R u65 Z213 65)⟩,⟨Z1102,(R (R Z4740 u78 78) u103 103),Z1102,Z1102⟩,⟨(R u106 Z2182 106),Z5312,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2946,(R (R Z6492 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z461,Z4116,(R (R Z7422 u64 64) u128 128),Z461⟩,⟨(R u27 Z1397 27),(R (R Z4858 u78 78) u103 103),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z5570,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3207 u128 128),Z6737,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4269 u90 90) u103 103),Z7582,(R Z676 u46 46)⟩,⟨Z1718,Z4999,Z1718,Z1718⟩,⟨Z2634,Z5862,Z2634,Z2634⟩,⟨Z3469,Z6896,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3741,(R (R Z7117 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z967 u91 91),Z4600,(R (R (R Z7796 u64 64) u95 95) u128 128),(R Z967 u91 91)⟩,⟨Z1970,(R Z5181 u86 86),Z1970,Z1970⟩,⟨(R u53 Z2820 53),Z6298,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z302,(R Z3974 u78 78),(R (R Z7262 u47 47) u95 95),Z302⟩,⟨Z1174,(R (R Z4763 u78 78) u86 86),Z1174,Z1174⟩,⟨Z2217,(R (R Z5364 u90 90) u103 103),Z2217,Z2217⟩,⟨(R u57 Z3002 57),Z6552,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z546,(R (R Z4146 u86 86) u103 103),(R (R Z7458 u47 47) u95 95),Z546⟩,⟨Z1479,(R Z4895 u78 78),Z1479,Z1479⟩,⟨(R Z2450 u109 109),Z5677,(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3321,Z6781,Z3321,Z3321⟩⟩,⟨⟨(R Z731 u47 47),(R Z4305 u90 90),(R (R (R Z7629 u46 46) u64 64) u128 128),(R Z731 u47 47)⟩,⟨Z1787,Z5039,Z1787,Z1787⟩,⟨Z2669,Z6002,Z2669,Z2669⟩,⟨Z3545,Z6934,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3791,(R (R (R Z7144 u64 64) u95 95) u128 128),(R u4 Z154 4)⟩,⟨(R u68 Z1004 68),Z4666,(R (R Z7837 u46 46) u47 47),(R u68 Z1004 68)⟩,⟨(R Z2053 u56 56),Z5223,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u120 Z2907 120) u128 128),Z6362,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4005 u78 78) u103 103),(R Z7298 u95 95),(R u4 Z345 4)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z4787 u78 78) u90 90),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2237,(R Z5405 u90 90),Z2237,Z2237⟩,⟨Z3066,Z6654,Z3066,Z3066⟩⟩,⟨⟨(R u68 Z586 68),(R Z4186 u86 86),(R Z7492 u95 95),(R u68 Z586 68)⟩,⟨Z1518,(R Z4920 u86 86),Z1518,Z1518⟩,⟨Z2491,(R Z5722 u103 103),Z2491,Z2491⟩,⟨Z3376,(R Z6814 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R Z757 u95 95),Z4398,(R Z7675 u47 47),(R Z757 u95 95)⟩,⟨(R u4 Z1828 4),(R Z5068 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2705 120),Z6078,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3591,Z6976,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3674,(R (R Z7031 u46 46) u47 47),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z4501,(R (R Z7727 u46 46) u47 47),(R u1 Z814 1)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z5112 u86 86),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2741 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3859,(R Z7198 u46 46),(R u68 Z174 68)⟩,⟨(R Z1070 u86 86),Z4721,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2167 106),Z5280,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2934 121),Z6442,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4048 u78 78),(R (R Z7382 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u27 Z1347 27),(R Z4842 u78 78),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2275,(R Z5539 u103 103),Z2275,Z2275⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6716,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z651 u109 109),Z4236,(R (R Z7545 u64 64) u128 128),(R Z651 u109 109)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z4950 u90 90),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2598,Z5814,Z2598,Z2598⟩,⟨Z3441,(R (R (R Z6855 u64 64) u95 95) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R Z7073 u95 95),(R u65 Z33 65)⟩,⟨(R Z914 u90 90),(R Z4542 u103 103),(R (R Z7773 u47 47) u95 95),(R Z914 u90 90)⟩,⟨Z1955,(R Z5159 u86 86),Z1955,Z1955⟩,⟨(R u53 Z2762 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z225,Z3882,(R Z7235 u47 47),Z225⟩,⟨Z1137,(R Z4746 u78 78),Z1137,Z1137⟩,⟨(R u106 Z2186 106),(R Z5333 u90 90),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2951 57),Z6506,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4122 u86 86),(R (R Z7433 u64 64) u128 128),(R u106 Z470 106)⟩,⟨(R u96 Z1438 96),(R Z4873 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),Z5576,(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3229,(R Z6745 u47 47),Z3229,Z3229⟩⟩,⟨⟨Z706,(R Z4277 u90 90),(R Z7593 u46 46),Z706⟩,⟨(R Z1738 u42 42),(R Z5005 u103 103),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2646,Z5954,Z2646,Z2646⟩,⟨Z3495,Z6902,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3762,(R Z7124 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z973 4),Z4612,Z7803,(R u4 Z973 4)⟩,⟨Z1974,(R Z5190 u86 86),Z1974,Z1974⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6312,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z315,(R (R Z3979 u78 78) u86 86),(R Z7274 u46 46),Z315⟩,⟨(R Z1179 u95 95),(R (R Z4768 u78 78) u90 90),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2222,(R (R Z5370 u90 90) u103 103),Z2222,Z2222⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6582 u95 95),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4165 u86 86),(R Z7470 u46 46),(R u4 Z555 4)⟩,⟨(R Z1496 u95 95),(R Z4902 u78 78),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2454,Z5692,Z2454,Z2454⟩,⟨Z3337,Z6787,Z3337,Z3337⟩⟩,⟨⟨Z736,(R Z4310 u90 90),Z7641,Z736⟩,⟨Z1793,Z5044,Z1793,Z1793⟩,⟨Z2690,Z6022,Z2690,Z2690⟩,⟨Z3564,(R Z6942 u46 46),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3799,(R (R Z7151 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u68 Z1012 68),Z4674,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u68 Z1012 68)⟩,⟨(R u120 Z2072 120),Z5229,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R u120 Z2911 120) u128 128),Z6374,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4016 u78 78),Z7307,(R u4 Z352 4)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z4793 u78 78) u90 90),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2241,(R Z5411 u90 90),Z2241,Z2241⟩,⟨(R Z3075 u64 64),(R (R Z6670 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4190 u90 90),(R Z7503 u95 95),(R u68 Z592 68)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z4926 u103 103),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R Z2501 u128 128),(R Z5736 u103 103),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3384,(R (R Z6828 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z762,Z4412,(R (R (R Z7684 u46 46) u64 64) u128 128),Z762⟩,⟨(R u4 Z1836 4),(R (R Z5074 u86 86) u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2716,(R (R Z6100 u64 64) u128 128),Z2716,Z2716⟩,⟨Z3596,Z6982,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,Z7038,(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z4509,(R Z7736 u95 95),(R u65 Z849 65)⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z5129 u86 86),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u117 Z2745 117),Z6178,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3863,Z7205,(R u1 Z181 1)⟩,⟨Z1090,Z4730,Z1090,Z1090⟩,⟨(R u106 Z2174 106),Z5293,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2938 121),Z6456,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4076,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u27 Z1358 27),(R Z4847 u78 78),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u106 Z2280 106),Z5553,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R Z3180 u61 61) u64 64),Z6725,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z657,Z4248,(R Z7569 u95 95),Z657⟩,⟨Z1659,Z4972,Z1659,Z1659⟩,⟨Z2605,Z5842,Z2605,Z2605⟩,⟨Z3452,(R Z6871 u47 47),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3727,Z7082,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u27 Z935 27),(R Z4548 u103 103),(R (R Z7784 u47 47) u95 95),(R u27 Z935 27)⟩,⟨Z1962,(R Z5164 u86 86),Z1962,Z1962⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6256,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z250,Z3886,Z7242,Z250⟩,⟨Z1153,(R (R Z4751 u78 78) u86 86),Z1153,Z1153⟩,⟨Z2193,(R Z5338 u90 90),Z2193,Z2193⟩,⟨(R u121 Z2974 121),(R (R Z6529 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z515,(R (R Z4128 u86 86) u90 90),(R Z7444 u95 95),Z515⟩,⟨Z1450,(R Z4884 u78 78),Z1450,Z1450⟩,⟨(R u106 Z2391 106),Z5585,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z6763 u64 64) u128 128),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z711,(R Z4292 u90 90),(R (R Z7601 u46 46) u95 95),Z711⟩,⟨(R u106 Z1746 106),(R Z5010 u103 103),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2659,Z5970,Z2659,Z2659⟩,⟨Z3527,(R Z6913 u46 46),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3778,(R (R Z7136 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u4 Z982 4),Z4618,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z982 4)⟩,⟨Z1990,(R Z5196 u90 90),Z1990,Z1990⟩,⟨(R u117 Z2847 117),Z6330,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z3986 u78 78) u90 90),(R Z7280 u47 47),(R Z330 u103 103)⟩,⟨Z1185,(R Z4775 u78 78),Z1185,Z1185⟩,⟨Z2226,(R Z5387 u90 90),Z2226,Z2226⟩,⟨(R u121 Z3026 121),Z6602,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4170 u86 86),(R (R Z7478 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1500,(R Z4907 u86 86),Z1500,Z1500⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5697,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3352,Z6795,Z3352,Z3352⟩⟩,⟨⟨Z744,Z4376,(R Z7652 u95 95),Z744⟩,⟨(R Z1814 u103 103),Z5054,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2694,Z6034,Z2694,Z2694⟩,⟨Z3574,(R Z6950 u95 95),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3806,(R (R Z7167 u46 46) u47 47),(R u68 Z162 68)⟩,⟨Z1018,Z4685,(R (R (R Z7852 u47 47) u64 64) u128 128),Z1018⟩,⟨Z2083,Z5234,Z2083,Z2083⟩,⟨(R u57 Z2918 57),Z6394,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4025 u78 78),(R Z7339 u46 46),(R u68 Z366 68)⟩,⟨Z1289,(R (R Z4798 u78 78) u90 90),Z1289,Z1289⟩,⟨Z2259,(R Z5521 u103 103),Z2259,Z2259⟩,⟨Z3088,Z6682,Z3088,Z3088⟩⟩,⟨⟨(R u45 Z603 45),Z4200,(R Z7513 u95 95),(R u45 Z603 45)⟩,⟨Z1567,Z4932,Z1567,Z1567⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5746 u103 103),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3390,(R Z6835 u46 46),Z3390,Z3390⟩⟩,⟨⟨Z780,Z4417,(R (R Z7696 u64 64) u128 128),Z780⟩,⟨(R u68 Z1851 68),(R (R Z5081 u86 86) u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z6114,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3633,(R Z6997 u46 46),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,Z7053,(R u65 Z24 65)⟩,⟨Z864,(R Z4526 u103 103),(R (R (R Z7740 u64 64) u95 95) u128 128),Z864⟩,⟨(R Z1945 u46 46),(R Z5137 u86 86),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2750 117),Z6194,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3874,Z7217,(R u65 Z206 65)⟩,⟨Z1098,(R Z4734 u78 78),Z1098,Z1098⟩,⟨(R u106 Z2178 106),Z5302,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2942 121),Z6474,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4101,(R Z7402 u95 95),(R u65 Z430 65)⟩,⟨(R u27 Z1366 27),(R (R Z4853 u78 78) u103 103),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2285,Z5558,Z2285,Z2285⟩,⟨Z3203,Z6732,Z3203,Z3203⟩⟩,⟨⟨Z664,(R Z4257 u90 90),(R (R Z7577 u64 64) u128 128),Z664⟩,⟨(R u65 Z1698 65),Z4978,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,Z5851,Z2610,Z2610⟩,⟨Z3458,(R (R Z6878 u46 46) u47 47),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3735,Z7099,(R u68 (R u65 Z63 65) 68)⟩,⟨Z950,Z4594,(R (R (R Z7791 u46 46) u47 47) u95 95),Z950⟩,⟨Z1966,(R Z5176 u86 86),Z1966,Z1966⟩,⟨Z2806,Z6274,Z2806,Z2806⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z3930 u103 103),(R (R Z7256 u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨Z1158,(R (R (R Z4757 u78 78) u86 86) u103 103),Z1158,Z1158⟩,⟨(R Z2212 u47 47),(R Z5357 u90 90),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6542,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z541,(R Z4136 u86 86),(R Z7454 u95 95),Z541⟩,⟨(R Z1471 u61 61),(R Z4889 u78 78),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2437,(R Z5661 u103 103),Z2437,Z2437⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z6770 u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z719,(R Z4301 u90 90),(R Z7615 u47 47),Z719⟩,⟨(R u106 Z1755 106),Z5027,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2663,Z5986,Z2663,Z2663⟩,⟨Z3538,(R Z6928 u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3784,(R Z7140 u95 95),(R u4 Z150 4)⟩,⟨(R u4 Z989 4),Z4654,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 Z989 4)⟩,⟨Z2030,(R Z5203 u90 90),Z2030,Z2030⟩,⟨(R u120 Z2898 120),(R (R Z6345 u64 64) u128 128),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3996 u78 78),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u96 Z1213 96),(R Z4781 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2233,(R Z5400 u90 90),Z2233,Z2233⟩,⟨(R u121 Z3037 121),(R Z6642 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4181 u86 86),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1508,(R Z4914 u86 86),Z1508,Z1508⟩,⟨Z2484,Z5707,Z2484,Z2484⟩,⟨Z3359,(R Z6802 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z753,(R Z4380 u103 103),(R (R (R Z7659 u64 64) u95 95) u128 128),Z753⟩,⟨Z1818,(R Z5059 u86 86),Z1818,Z1818⟩,⟨Z2700,Z6054,Z2700,Z2700⟩,⟨Z3579,Z6966,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3830,(R Z7179 u95 95),(R u68 Z166 68)⟩,⟨(R u53 Z1032 53),Z4690,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5255,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2926 57),Z6406,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4032 u78 78),(R Z7349 u46 46),(R u68 Z373 68)⟩,⟨Z1305,(R Z4819 u78 78),Z1305,Z1305⟩,⟨Z2267,Z5527,Z2267,Z2267⟩,⟨Z3098,(R (R (R Z6698 u46 46) u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z620,(R Z4210 u103 103),(R (R Z7530 u64 64) u128 128),Z620⟩,⟨(R u27 Z1571 27),(R Z4938 u90 90),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5797,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3417,(R Z6845 u47 47),Z3417,Z3417⟩⟩,⟨⟨Z791,(R Z4470 u103 103),(R (R Z7702 u47 47) u95 95),Z791⟩,⟨(R u68 Z1859 68),(R (R Z5086 u86 86) u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2731 53),Z6130,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3641,(R Z7007 u95 95),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R (R Z7026 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u96 Z804 96),Z4493,(R (R Z7722 u64 64) u128 128),(R u96 Z804 96)⟩,⟨Z1865,(R Z5108 u86 86),Z1865,Z1865⟩,⟨(R u117 Z2738 117),Z6150,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3841,Z7191,(R u68 Z171 68)⟩,⟨(R u117 Z1065 117),Z4705,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u106 Z2163 106),(R Z5266 u103 103),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2931 121),Z6426,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z387,(R Z4044 u78 78),(R (R Z7367 u47 47) u95 95),Z387⟩,⟨Z1313,(R Z4825 u78 78),Z1313,Z1313⟩,⟨(R u106 Z2272 106),(R Z5535 u103 103),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3103 u128 128),(R (R Z6710 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4229,(R (R Z7536 u47 47) u95 95),(R (R Z648 u78 78) u109 109)⟩,⟨(R u96 Z1646 96),(R Z4946 u90 90),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2581,Z5806,Z2581,Z2581⟩,⟨Z3425,(R (R Z6852 u46 46) u95 95),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R (R Z7067 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z885,(R Z4534 u103 103),(R (R (R Z7765 u46 46) u64 64) u128 128),Z885⟩,⟨(R Z1950 u46 46),(R (R Z5146 u86 86) u103 103),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2759 53),(R Z6222 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3879,(R (R Z7226 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1129,(R Z4742 u78 78),Z1129,Z1129⟩,⟨(R u106 Z2183 106),(R Z5328 u90 90),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2947 57),Z6494,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4118,(R Z7425 u95 95),(R Z462 u42 42)⟩,⟨(R u27 Z1398 27),(R Z4869 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z5571,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3208 u128 128),Z6738,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4270 u90 90) u103 103),Z7586,(R Z677 u46 46)⟩,⟨(R Z1734 u42 42),Z5000,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2635,Z5866,Z2635,Z2635⟩,⟨Z3470,(R Z6897 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3756,Z7118,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z968 u91 91),Z4601,Z7798,(R Z968 u91 91)⟩,⟨Z1971,(R Z5182 u86 86),Z1971,Z1971⟩,⟨(R u53 Z2821 53),Z6302,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z303,(R Z3976 u78 78),(R (R (R Z7264 u64 64) u95 95) u128 128),Z303⟩,⟨(R Z1176 u95 95),(R (R Z4765 u78 78) u86 86),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2219,(R (R Z5366 u90 90) u103 103),Z2219,Z2219⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6566 u64 64) u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4148 u86 86) u103 103),(R Z7459 u95 95),(R u4 Z548 4)⟩,⟨Z1481,(R Z4896 u78 78),Z1481,Z1481⟩,⟨(R (R Z2451 u103 103) u109 109),Z5678,(R (R Z2451 u103 103) u109 109),(R (R Z2451 u103 103) u109 109)⟩,⟨Z3323,Z6782,Z3323,Z3323⟩⟩,⟨⟨Z732,(R Z4306 u90 90),(R (R (R Z7631 u47 47) u64 64) u128 128),Z732⟩,⟨Z1788,Z5040,Z1788,Z1788⟩,⟨Z2670,Z6006,Z2670,Z2670⟩,⟨Z3547,(R Z6937 u95 95),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3792,Z7145,(R u4 Z155 4)⟩,⟨(R u68 Z1006 68),Z4668,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z1006 68)⟩,⟨(R Z2056 u56 56),(R Z5224 u103 103),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2908 120),Z6364,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4006 u78 78) u103 103),(R Z7303 u46 46),(R u4 Z346 4)⟩,⟨Z1235,(R (R (R Z4788 u78 78) u90 90) u103 103),Z1235,Z1235⟩,⟨Z2238,(R Z5406 u90 90),Z2238,Z2238⟩,⟨Z3072,(R Z6658 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z587 68),(R Z4187 u86 86),Z7494,(R u68 Z587 68)⟩,⟨Z1519,(R Z4921 u90 90),Z1519,Z1519⟩,⟨Z2493,(R Z5723 u103 103),Z2493,Z2493⟩,⟨Z3378,(R (R Z6817 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z758,Z4400,(R (R Z7677 u64 64) u128 128),Z758⟩,⟨(R u4 Z1831 4),(R Z5070 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2706,(R Z6086 u46 46),Z2706,Z2706⟩,⟨Z3593,(R Z6978 u46 46),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4502,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5113 u86 86),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u117 Z2742 117),(R (R Z6168 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z175,Z3860,(R Z7199 u47 47),Z175⟩,⟨Z1079,Z4722,Z1079,Z1079⟩,⟨(R u106 Z2169 106),Z5282,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2935 121),(R (R Z6446 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4052 u86 86),(R (R Z7387 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R u27 Z1349 27),(R Z4843 u78 78),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2276,(R Z5540 u103 103),Z2276,Z2276⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6718,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z653,Z4244,(R (R (R Z7563 u46 46) u64 64) u128 128),Z653⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z4951 u90 90),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2599,Z5815,Z2599,Z2599⟩,⟨Z3443,(R Z6859 u46 46),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3724,Z7077,(R u65 Z34 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4545 u103 103),(R Z7777 u95 95),(R (R Z915 u86 86) u90 90)⟩,⟨Z1957,(R Z5160 u86 86),Z1957,Z1957⟩,⟨(R u53 Z2763 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z228,Z3883,(R (R Z7237 u64 64) u128 128),Z228⟩,⟨Z1146,(R Z4748 u78 78),Z1146,Z1146⟩,⟨(R u106 Z2187 106),(R Z5334 u90 90),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2953 57),Z6510,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4124 u86 86),(R Z7435 u95 95),(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 Z1439 96),(R Z4874 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2385 106),Z5578,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z6747 u64 64) u128 128),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z707,(R Z4289 u90 90),(R (R Z7596 u64 64) u128 128),Z707⟩,⟨Z1739,(R Z5006 u103 103),Z1739,Z1739⟩,⟨Z2648,Z5958,Z2648,Z2648⟩,⟨Z3501,Z6904,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3763,(R Z7125 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z976 4),Z4613,(R Z7805 u47 47),(R u4 Z976 4)⟩,⟨Z1975,(R Z5191 u86 86),Z1975,Z1975⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6314 u95 95),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z321,(R (R Z3980 u78 78) u86 86),(R Z7275 u47 47),Z321⟩,⟨(R Z1180 u95 95),(R Z4770 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2223,(R (R Z5371 u90 90) u103 103),Z2223,Z2223⟩,⟨(R u57 Z3013 57),(R (R Z6588 u46 46) u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4166 u86 86),(R (R Z7473 u64 64) u128 128),(R u4 Z557 4)⟩,⟨(R Z1497 u95 95),(R Z4903 u78 78),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2472,Z5693,Z2472,Z2472⟩,⟨Z3339,(R Z6789 u46 46),Z3339,Z3339⟩⟩,⟨⟨Z738,(R Z4312 u90 90),(R (R Z7642 u64 64) u128 128),Z738⟩,⟨Z1799,Z5045,Z1799,Z1799⟩,⟨(R Z2691 u56 56),(R (R Z6026 u64 64) u128 128),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3566,(R Z6943 u47 47),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3801,(R (R Z7157 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u68 Z1013 68),Z4681,(R (R Z7848 u64 64) u128 128),(R u68 Z1013 68)⟩,⟨(R u120 Z2073 120),Z5230,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2914 57),Z6378,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4022 u78 78),(R (R Z7319 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),(R (R Z4794 u78 78) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R Z5415 u90 90),Z2242,Z2242⟩,⟨(R Z3077 u64 64),(R (R Z6672 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z595,(R Z4192 u90 90),(R Z7508 u46 46),Z595⟩,⟨(R u27 Z1564 27),Z4928,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2503 u128 128),(R Z5741 u103 103),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3385,Z6829,Z3385,Z3385⟩⟩,⟨⟨Z765,Z4413,(R (R (R Z7686 u47 47) u64 64) u128 128),Z765⟩,⟨(R u4 Z1837 4),(R (R Z5076 u86 86) u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),Z6102,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3613,(R Z6983 u95 95),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,Z7042,(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z4510,(R (R Z7737 u46 46) u95 95),(R u65 Z851 65)⟩,⟨Z1924,(R Z5132 u86 86),Z1924,Z1924⟩,⟨(R u117 Z2747 117),Z6182,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3866,(R Z7206 u95 95),(R u1 Z186 1)⟩,⟨Z1092,Z4731,Z1092,Z1092⟩,⟨(R u106 Z2175 106),Z5295,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2939 121),(R Z6458 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4080 u103 103),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u27 Z1363 27),(R Z4848 u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u106 Z2281 106),Z5554,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z6726,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z658,Z4249,(R Z7574 u46 46),Z658⟩,⟨(R u1 Z1663 1),Z4974,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z5844,Z2607,Z2607⟩,⟨Z3454,(R (R Z6873 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3729,(R Z7086 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨Z940,(R Z4549 u103 103),(R (R (R Z7786 u64 64) u95 95) u128 128),Z940⟩,⟨Z1963,(R Z5172 u86 86),Z1963,Z1963⟩,⟨(R u117 Z2784 117),Z6266,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z251,(R Z3895 u78 78),(R Z7245 u47 47),Z251⟩,⟨Z1154,(R (R (R Z4752 u78 78) u86 86) u90 90),Z1154,Z1154⟩,⟨Z2198,(R Z5339 u90 90),Z2198,Z2198⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z6530 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z526,(R Z4133 u86 86),(R Z7449 u46 46),Z526⟩,⟨Z1461,(R Z4886 u78 78),Z1461,Z1461⟩,⟨(R (R Z2398 u78 78) u109 109),Z5586,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R (R Z3237 u47 47) u61 61),Z6764,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z713,(R Z4293 u90 90),(R (R Z7602 u47 47) u95 95),Z713⟩,⟨(R u106 Z1749 106),(R Z5011 u103 103),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2660,Z5974,Z2660,Z2660⟩,⟨Z3530,(R Z6914 u47 47),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3780,(R Z7137 u95 95),(R u4 Z147 4)⟩,⟨(R u4 Z984 4),Z4620,(R Z7823 u46 46),(R u4 Z984 4)⟩,⟨(R Z1998 u47 47),(R (R Z5197 u90 90) u103 103),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u120 Z2891 120),(R Z6334 u46 46),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z332 u103 103),(R (R Z3988 u78 78) u90 90),(R (R Z7282 u64 64) u128 128),(R Z332 u103 103)⟩,⟨(R Z1203 u32 32),(R Z4777 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2228,(R Z5388 u90 90),Z2228,Z2228⟩,⟨(R u121 Z3027 121),(R (R Z6626 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4172 u86 86),(R (R Z7482 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1505,(R Z4909 u86 86),Z1505,Z1505⟩,⟨(R (R Z2479 u47 47) u64 64),Z5699,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3353,Z6796,Z3353,Z3353⟩⟩,⟨⟨Z746,(R Z4377 u103 103),(R (R Z7656 u46 46) u95 95),Z746⟩,⟨Z1815,Z5055,Z1815,Z1815⟩,⟨(R u120 Z2697 120),Z6038,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3575,(R (R Z6958 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3808,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1023,Z4686,Z1023,Z1023⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z5247 u103 103),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u57 Z2920 57),(R (R Z6398 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4026 u78 78),(R (R Z7342 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1299,(R Z4814 u78 78),Z1299,Z1299⟩,⟨Z2261,Z5523,Z2261,Z2261⟩,⟨Z3092,(R (R Z6686 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u45 Z608 45),Z4206,(R (R Z7521 u64 64) u128 128),(R u45 Z608 45)⟩,⟨Z1568,Z4934,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5750 u103 103),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3412,(R Z6836 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R Z783 u32 32),Z4418,(R Z7697 u95 95),(R Z783 u32 32)⟩,⟨(R u68 Z1853 68),(R (R Z5082 u86 86) u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),Z6116,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3635,(R (R Z7000 u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,Z7057,(R u65 Z25 65)⟩,⟨Z873,(R Z4528 u103 103),(R (R Z7747 u64 64) u128 128),Z873⟩,⟨(R Z1946 u46 46),(R (R Z5139 u86 86) u103 103),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2751 117),Z6196,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3875,(R Z7218 u95 95),(R u65 Z207 65)⟩,⟨Z1099,(R (R Z4735 u78 78) u90 90),Z1099,Z1099⟩,⟨(R u106 Z2179 106),Z5305,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2943 121),(R Z6478 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4104,(R (R Z7410 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R u27 Z1367 27),(R (R Z4854 u78 78) u103 103),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2287,Z5566,Z2287,Z2287⟩,⟨Z3204,Z6733,Z3204,Z3204⟩⟩,⟨⟨Z666,(R Z4258 u90 90),Z7578,Z666⟩,⟨(R u65 Z1700 65),(R Z4991 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z5852,Z2611,Z2611⟩,⟨Z3462,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3737,(R (R Z7106 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z956,Z4596,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z956⟩,⟨Z1967,(R Z5177 u86 86),Z1967,Z1967⟩,⟨(R u53 Z2817 53),(R Z6282 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3966,(R Z7257 u95 95),(R (R Z280 u78 78) u86 86)⟩,⟨Z1161,(R (R Z4759 u78 78) u86 86),Z1161,Z1161⟩,⟨(R Z2214 u47 47),(R Z5358 u90 90),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2999,Z6546,Z2999,Z2999⟩⟩,⟨⟨(R Z543 u91 91),(R Z4142 u86 86),(R Z7455 u95 95),(R Z543 u91 91)⟩,⟨(R Z1472 u61 61),(R Z4891 u78 78),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2446,(R Z5662 u103 103),Z2446,Z2446⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z6775 u46 46),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z722,(R Z4302 u90 90),(R (R Z7622 u64 64) u128 128),Z722⟩,⟨Z1761,Z5028,Z1761,Z1761⟩,⟨Z2665,Z5990,Z2665,Z2665⟩,⟨Z3539,(R Z6929 u47 47),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3786,(R (R Z7141 u46 46) u95 95),(R u4 Z151 4)⟩,⟨(R u4 Z990 4),Z4656,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u4 Z990 4)⟩,⟨Z2032,(R Z5205 u90 90),Z2032,Z2032⟩,⟨(R u120 Z2901 120),(R (R Z6346 u64 64) u128 128),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4001 u78 78),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u96 Z1216 96),(R Z4782 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2234,(R Z5401 u90 90),Z2234,Z2234⟩,⟨(R u121 Z3039 121),Z6646,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4182 u86 86),(R (R Z7488 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1509,(R Z4915 u86 86),Z1509,Z1509⟩,⟨Z2485,(R Z5718 u103 103),Z2485,Z2485⟩,⟨Z3372,(R Z6803 u47 47),Z3372,Z3372⟩⟩,⟨⟨(R Z754 u95 95),Z4385,(R (R Z7666 u64 64) u128 128),(R Z754 u95 95)⟩,⟨(R u4 Z1822 4),(R (R Z5062 u86 86) u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2701,Z6058,Z2701,Z2701⟩,⟨Z3585,(R Z6967 u46 46),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3833,(R Z7184 u46 46),(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),Z4692,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5257,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2927 57),Z6410,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4037 u78 78),(R (R Z7352 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1309,(R Z4820 u78 78),Z1309,Z1309⟩,⟨(R Z2268 u42 42),Z5529,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3099 u128 128),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z637,(R Z4212 u103 103),(R Z7531 u95 95),Z637⟩,⟨(R u27 Z1572 27),(R Z4940 u90 90),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5799,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3418,(R (R Z6847 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u96 Z792 96),(R Z4472 u103 103),(R Z7703 u95 95),(R u96 Z792 96)⟩,⟨(R u68 Z1860 68),(R (R Z5087 u86 86) u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),Z6132,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3642,(R (R (R Z7008 u64 64) u95 95) u128 128),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3671,(R Z7027 u46 46),(R u1 Z11 1)⟩,⟨(R Z806 u78 78),Z4494,(R Z7724 u47 47),(R Z806 u78 78)⟩,⟨Z1871,(R Z5109 u86 86),Z1871,Z1871⟩,⟨(R u117 Z2739 117),(R Z6158 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3854,(R Z7193 u95 95),(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),Z4706,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2164 106),(R Z5267 u103 103),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2932 121),Z6430,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4046 u78 78),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u1 Z389 1)⟩,⟨(R u27 Z1344 27),(R (R Z4838 u78 78) u103 103),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2273,(R Z5536 u103 103),Z2273,Z2273⟩,⟨(R Z3104 u128 128),(R (R Z6712 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4230,(R Z7537 u95 95),(R (R Z649 u78 78) u109 109)⟩,⟨(R u96 Z1649 96),(R Z4947 u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2582,Z5809,Z2582,Z2582⟩,⟨Z3427,(R (R Z6853 u47 47) u95 95),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,Z7071,(R u65 Z31 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4536 u103 103),(R (R (R Z7767 u47 47) u64 64) u128 128),(R (R Z911 u86 86) u90 90)⟩,⟨Z1952,(R (R Z5147 u86 86) u103 103),Z1952,Z1952⟩,⟨(R u53 Z2760 53),Z6226,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3880,Z7227,(R u65 Z218 65)⟩,⟨Z1134,(R Z4744 u78 78),Z1134,Z1134⟩,⟨(R u106 Z2184 106),(R (R Z5329 u90 90) u103 103),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2948 57),(R Z6498 u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4120,Z7428,(R Z464 u42 42)⟩,⟨(R u27 Z1403 27),(R Z4870 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z5572,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3209,(R Z6739 u95 95),Z3209,Z3209⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4271 u90 90) u103 103),(R (R Z7587 u64 64) u128 128),(R Z678 u46 46)⟩,⟨Z1735,Z5001,Z1735,Z1735⟩,⟨Z2639,Z5868,Z2639,Z2639⟩,⟨Z3471,(R (R Z6900 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3758,(R Z7119 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z969 u91 91),Z4604,(R Z7800 u47 47),(R Z969 u91 91)⟩,⟨Z1972,(R Z5184 u86 86),Z1972,Z1972⟩,⟨(R u53 Z2822 53),Z6306,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z304,(R (R Z3977 u78 78) u86 86),(R (R Z7271 u64 64) u128 128),Z304⟩,⟨(R Z1177 u95 95),(R (R Z4766 u78 78) u86 86),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2220,(R (R Z5367 u90 90) u103 103),Z2220,Z2220⟩,⟨(R u57 Z3010 57),(R (R Z6568 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4153 u86 86),(R (R (R Z7460 u64 64) u95 95) u128 128),(R u4 Z551 4)⟩,⟨Z1490,(R Z4897 u78 78),Z1490,Z1490⟩,⟨(R Z2452 u103 103),Z5679,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3325,Z6783,Z3325,Z3325⟩⟩,⟨⟨Z733,(R Z4308 u90 90),(R Z7634 u95 95),Z733⟩,⟨Z1789,Z5041,Z1789,Z1789⟩,⟨Z2675,Z6010,Z2675,Z2675⟩,⟨Z3550,Z6940,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3793,(R Z7148 u46 46),(R u4 Z156 4)⟩,⟨(R u68 Z1008 68),Z4672,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u68 Z1008 68)⟩,⟨(R u120 Z2068 120),Z5226,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R u120 Z2909 120) u128 128),(R Z6366 u95 95),(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4008 u78 78) u103 103),(R Z7304 u47 47),(R u4 Z347 4)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z4790 u78 78) u90 90),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2239,(R Z5409 u90 90),Z2239,Z2239⟩,⟨(R Z3073 u64 64),(R Z6662 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4188 u86 86),Z7499,(R u68 Z589 68)⟩,⟨Z1520,Z4923,Z1520,Z1520⟩,⟨Z2495,(R Z5724 u103 103),Z2495,Z2495⟩,⟨Z3380,(R Z6820 u95 95),Z3380,Z3380⟩⟩,⟨⟨Z759,Z4402,(R (R Z7681 u64 64) u128 128),Z759⟩,⟨(R u4 Z1833 4),(R Z5071 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2709 120),Z6094,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3594,(R Z6979 u47 47),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,(R (R (R Z7035 u47 47) u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z4505,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u65 Z843 65)⟩,⟨(R u117 Z1903 117),(R Z5114 u86 86),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2743 117),Z6170,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3861,(R (R Z7201 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1087,Z4726,Z1087,Z1087⟩,⟨(R u106 Z2171 106),Z5283,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2936 121),(R (R Z6448 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4056,(R (R Z7391 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R u27 Z1352 27),(R Z4844 u78 78),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2278,(R Z5541 u103 103),Z2278,Z2278⟩,⟨Z3158,Z6719,Z3158,Z3158⟩⟩,⟨⟨Z654,Z4245,(R (R (R Z7565 u47 47) u64 64) u128 128),Z654⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z4967,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2601,Z5816,Z2601,Z2601⟩,⟨Z3446,(R (R Z6862 u64 64) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3725,(R Z7078 u46 46),Z35⟩,⟨(R (R Z916 u86 86) u90 90),(R Z4546 u103 103),(R (R Z7779 u47 47) u95 95),(R (R Z916 u86 86) u90 90)⟩,⟨Z1959,(R Z5162 u86 86),Z1959,Z1959⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6234,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z248,Z3884,Z7238,Z248⟩,⟨Z1150,(R Z4749 u78 78),Z1150,Z1150⟩,⟨(R u106 Z2188 106),(R Z5335 u90 90),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2955 57),Z6514,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z493,(R (R Z4125 u86 86) u90 90),Z7439,Z493⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z4875 u78 78),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R u106 Z2386 106),Z5579,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6751,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z708,(R Z4290 u90 90),(R Z7597 u95 95),Z708⟩,⟨(R u106 Z1740 106),(R Z5007 u103 103),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2649,Z5962,Z2649,Z2649⟩,⟨Z3505,(R Z6908 u95 95),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3775,(R (R Z7127 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z978 4),Z4614,Z7806,(R u4 Z978 4)⟩,⟨Z1976,(R Z5192 u86 86),Z1976,Z1976⟩,⟨(R u117 Z2843 117),Z6322,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z328,(R Z3982 u78 78),(R (R Z7277 u64 64) u128 128),Z328⟩,⟨(R Z1181 u95 95),(R Z4772 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2224,(R (R Z5372 u90 90) u103 103),Z2224,Z2224⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6590 u47 47) u95 95),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4167 u86 86),(R Z7475 u46 46),(R u4 Z560 4)⟩,⟨Z1498,(R Z4904 u86 86),Z1498,Z1498⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5695,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3341,(R (R Z6792 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z740,Z4373,(R Z7649 u47 47),Z740⟩,⟨Z1805,Z5046,Z1805,Z1805⟩,⟨(R Z2692 u56 56),(R (R Z6028 u64 64) u128 128),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3568,(R (R Z6945 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3803,(R Z7160 u47 47),(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),Z4682,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u68 Z1015 68)⟩,⟨(R u120 Z2076 120),Z5232,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2916 57),Z6382,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4023 u78 78),(R Z7323 u95 95),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),(R (R Z4796 u78 78) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2247,(R Z5416 u90 90),Z2247,Z2247⟩,⟨Z3086,(R Z6674 u46 46),Z3086,Z3086⟩⟩,⟨⟨Z599,Z4197,(R (R Z7511 u64 64) u128 128),Z599⟩,⟨(R u27 Z1565 27),Z4930,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2505 u128 128),(R Z5742 u103 103),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3386,(R Z6830 u95 95),Z3386,Z3386⟩⟩,⟨⟨Z773,Z4414,(R (R Z7687 u64 64) u128 128),Z773⟩,⟨(R u4 Z1838 4),(R (R (R Z5077 u86 86) u90 90) u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),Z6106,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3620,(R Z6989 u47 47),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,Z7048,(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z4518 u103 103),(R (R Z7738 u47 47) u95 95),(R u65 Z854 65)⟩,⟨Z1931,(R Z5133 u86 86),Z1931,Z1931⟩,⟨(R u117 Z2748 117),Z6186,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z187 1),Z3868,(R Z7212 u47 47),(R u1 Z187 1)⟩,⟨Z1093,Z4732,Z1093,Z1093⟩,⟨(R u106 Z2176 106),Z5296,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2940 121),Z6466,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4088,Z7398,(R u65 Z427 65)⟩,⟨(R u27 Z1364 27),(R (R Z4850 u78 78) u103 103),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u106 Z2282 106),Z5556,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z6727 u46 46),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z660,Z4250,(R Z7575 u47 47),Z660⟩,⟨(R u65 Z1689 65),Z4976,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,Z5845,Z2608,Z2608⟩,⟨Z3455,(R Z6875 u47 47),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3732,(R (R Z7094 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z944,(R Z4550 u103 103),(R (R Z7788 u47 47) u95 95),Z944⟩,⟨Z1964,(R Z5173 u86 86),Z1964,Z1964⟩,⟨(R u117 Z2785 117),Z6270,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z3902 u86 86),(R (R Z7247 u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨Z1155,(R (R Z4754 u78 78) u86 86),Z1155,Z1155⟩,⟨Z2204,(R (R Z5352 u90 90) u103 103),Z2204,Z2204⟩,⟨(R u121 Z2977 121),(R (R Z6532 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z532,(R Z4134 u86 86),(R (R Z7452 u64 64) u128 128),Z532⟩,⟨(R Z1469 u61 61),(R Z4887 u78 78),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2433,(R Z5654 u103 103),Z2433,Z2433⟩,⟨(R Z3258 u128 128),Z6768,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z716,(R Z4294 u90 90),(R Z7603 u95 95),Z716⟩,⟨Z1750,Z5022,Z1750,Z1750⟩,⟨Z2661,Z5978,Z2661,Z2661⟩,⟨Z3531,(R (R Z6916 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3782,(R Z7138 u95 95),(R u4 Z148 4)⟩,⟨(R u4 Z986 4),Z4650,Z7825,(R u4 Z986 4)⟩,⟨(R Z2001 u47 47),(R Z5199 u90 90),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u120 Z2892 120),(R Z6338 u47 47),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R Z333 u103 103),(R Z3993 u78 78),(R (R Z7286 u64 64) u128 128),(R Z333 u103 103)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4778 u78 78),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2230,(R Z5389 u90 90),Z2230,Z2230⟩,⟨(R u121 Z3028 121),(R (R Z6628 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4177 u86 86),(R (R Z7483 u46 46) u47 47),(R u4 Z566 4)⟩,⟨Z1506,(R (R Z4910 u86 86) u103 103),Z1506,Z1506⟩,⟨Z2481,Z5701,Z2481,Z2481⟩,⟨Z3355,(R Z6797 u95 95),Z3355,Z3355⟩⟩,⟨⟨Z749,(R Z4378 u103 103),(R (R Z7657 u47 47) u95 95),Z749⟩,⟨(R Z1816 u103 103),Z5056,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u120 Z2698 120),Z6042,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3577,(R Z6962 u95 95),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3809,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u53 Z1027 53),Z4688,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u57 (R u45 Z2100 45) 57),Z5249,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u57 Z2921 57),(R (R Z6400 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4028 u78 78),Z7343,(R u68 Z371 68)⟩,⟨Z1300,(R (R Z4815 u78 78) u103 103),Z1300,Z1300⟩,⟨(R Z2264 u42 42),Z5525,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3093,(R (R Z6688 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u45 Z609 45),Z4208,(R Z7522 u95 95),(R u45 Z609 45)⟩,⟨Z1569,Z4935,Z1569,Z1569⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5751 u103 103),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3413,(R (R Z6838 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R Z784 u32 32),Z4420,(R Z7698 u95 95),(R Z784 u32 32)⟩,⟨(R u68 Z1854 68),(R (R Z5083 u86 86) u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2728 53),Z6118,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3637,(R (R Z7005 u46 46) u95 95),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,Z7058,(R u65 Z26 65)⟩,⟨Z877,(R Z4529 u103 103),(R (R Z7753 u64 64) u128 128),Z877⟩,⟨Z1947,(R (R Z5141 u86 86) u103 103),Z1947,Z1947⟩,⟨(R u117 Z2752 117),Z6206,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3876,Z7221,(R u65 Z208 65)⟩,⟨Z1100,(R Z4737 u78 78),Z1100,Z1100⟩,⟨(R u106 Z2180 106),Z5310,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2944 121),(R Z6482 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z436,Z4109,Z7411,Z436⟩,⟨Z1394,(R (R Z4856 u78 78) u103 103),Z1394,Z1394⟩,⟨Z2293,Z5567,Z2293,Z2293⟩,⟨(R Z3205 u128 128),Z6734,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z669,(R Z4265 u90 90),(R Z7579 u95 95),Z669⟩,⟨Z1706,Z4993,Z1706,Z1706⟩,⟨Z2613,Z5855,Z2613,Z2613⟩,⟨Z3465,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3738,(R Z7109 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z964 u91 91),Z4597,(R (R Z7794 u47 47) u95 95),(R Z964 u91 91)⟩,⟨Z1968,(R Z5178 u86 86),Z1968,Z1968⟩,⟨(R u53 Z2818 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z281,Z3967,(R Z7259 u95 95),Z281⟩,⟨Z1162,(R (R Z4761 u78 78) u86 86),Z1162,Z1162⟩,⟨(R Z2215 u47 47),(R Z5360 u90 90),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3000 57),Z6548,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4144 u86 86),(R Z7456 u95 95),(R Z544 u91 91)⟩,⟨(R Z1473 u61 61),(R Z4892 u78 78),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2448 u103 103) u109 109),Z5673,(R (R Z2448 u103 103) u109 109),(R (R Z2448 u103 103) u109 109)⟩,⟨(R Z3263 u95 95),(R Z6776 u47 47),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R Z729 u47 47),(R Z4303 u90 90),(R (R Z7626 u64 64) u128 128),(R Z729 u47 47)⟩,⟨Z1765,Z5036,Z1765,Z1765⟩,⟨Z2666,Z5992,Z2666,Z2666⟩,⟨Z3540,(R (R Z6931 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3787,(R (R Z7142 u47 47) u95 95),(R u4 Z152 4)⟩,⟨(R u68 Z999 68),Z4662,(R (R Z7832 u64 64) u128 128),(R u68 Z999 68)⟩,⟨Z2035,(R Z5206 u90 90),Z2035,Z2035⟩,⟨(R u120 Z2904 120),Z6350,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4002 u78 78),Z7296,(R u4 Z340 4)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z4783 u78 78),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2235,(R Z5402 u90 90),Z2235,Z2235⟩,⟨(R Z3050 u91 91),(R (R Z6650 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4184 u86 86),Z7490,(R u68 Z581 68)⟩,⟨Z1510,(R Z4918 u86 86),Z1510,Z1510⟩,⟨Z2487,(R Z5719 u103 103),Z2487,Z2487⟩,⟨Z3373,(R (R Z6805 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R Z755 u95 95),Z4388,(R Z7670 u47 47),(R Z755 u95 95)⟩,⟨(R u4 Z1825 4),(R Z5064 u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2703 120),Z6062,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3586,(R Z6968 u47 47),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3835,(R Z7185 u47 47),(R u68 Z168 68)⟩,⟨Z1044,Z4701,Z1044,Z1044⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5259 u103 103),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2928 57),(R Z6414 u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4038 u78 78),(R Z7353 u95 95),(R u68 Z378 68)⟩,⟨Z1310,(R Z4821 u78 78),Z1310,Z1310⟩,⟨(R u106 Z2269 106),Z5530,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3100 u128 128),(R Z6702 u47 47),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z639,Z4217,(R Z7532 u95 95),Z639⟩,⟨Z1573,(R (R Z4941 u90 90) u103 103),Z1573,Z1573⟩,⟨Z2560,Z5800,Z2560,Z2560⟩,⟨Z3420,(R Z6848 u95 95),Z3420,Z3420⟩⟩,⟨⟨Z793,Z4478,(R (R (R Z7704 u64 64) u95 95) u128 128),Z793⟩,⟨(R u68 Z1862 68),(R Z5103 u86 86),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),(R Z6134 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3644,(R Z7013 u47 47),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R (R Z7030 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z811,Z4496,(R (R Z7726 u64 64) u128 128),Z811⟩,⟨(R u53 Z1874 53),(R Z5110 u86 86),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2740 117),Z6162,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3858,Z7197,(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),Z4708,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z2166 106),Z5278,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2933 121),(R Z6438 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4047 u78 78),(R Z7373 u46 46),(R u1 Z392 1)⟩,⟨(R u27 Z1346 27),(R Z4840 u78 78),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2274,(R Z5537 u103 103),Z2274,Z2274⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6713,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4233,(R (R (R Z7538 u64 64) u95 95) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z4949 u90 90),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2585,Z5810,Z2585,Z2585⟩,⟨Z3430,(R Z6854 u95 95),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,Z7072,(R u65 Z32 65)⟩,⟨(R Z913 u86 86),(R Z4541 u103 103),(R (R Z7768 u64 64) u128 128),(R Z913 u86 86)⟩,⟨Z1954,(R Z5158 u86 86),Z1954,Z1954⟩,⟨(R u53 Z2761 53),(R (R Z6229 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3881,(R Z7234 u46 46),(R u65 Z219 65)⟩,⟨Z1135,(R Z4745 u78 78),Z1135,Z1135⟩,⟨(R u106 Z2185 106),(R Z5331 u90 90),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2950 57),Z6502,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4121 u86 86),(R Z7430 u46 46),(R Z466 u42 42)⟩,⟨(R Z1420 u32 32),(R Z4871 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z5575,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3211,(R Z6744 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z705,(R (R Z4272 u90 90) u103 103),(R Z7588 u95 95),Z705⟩,⟨(R Z1736 u42 42),(R Z5003 u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2645,Z5872,Z2645,Z2645⟩,⟨Z3472,Z6901,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3759,Z7123,(R u68 (R u65 Z115 65) 68)⟩,⟨Z970,Z4609,(R (R Z7802 u64 64) u128 128),Z970⟩,⟨Z1973,(R Z5186 u86 86),Z1973,Z1973⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6310,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z309,(R (R Z3978 u78 78) u86 86),Z7273,Z309⟩,⟨Z1178,(R (R Z4767 u78 78) u86 86),Z1178,Z1178⟩,⟨Z2221,(R (R Z5368 u90 90) u103 103),Z2221,Z2221⟩,⟨(R u57 Z3011 57),(R Z6574 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4164 u86 86),(R (R Z7467 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R Z1495 u95 95),(R Z4901 u78 78),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2453 u103 103) u109 109),Z5690,(R (R Z2453 u103 103) u109 109),(R (R Z2453 u103 103) u109 109)⟩,⟨Z3331,(R Z6784 u95 95),Z3331,Z3331⟩⟩,⟨⟨Z735,(R Z4309 u90 90),(R Z7640 u47 47),Z735⟩,⟨Z1790,Z5042,Z1790,Z1790⟩,⟨Z2681,(R Z6018 u47 47),Z2681,Z2681⟩,⟨Z3563,Z6941,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3797,Z7150,(R u4 Z157 4)⟩,⟨(R u68 Z1010 68),Z4673,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z1010 68)⟩,⟨(R u120 Z2070 120),Z5228,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R u120 Z2910 120) u128 128),Z6370,(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4014 u78 78),(R (R Z7306 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u57 Z1242 57),(R (R Z4792 u78 78) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2240,(R Z5410 u90 90),Z2240,Z2240⟩,⟨(R Z3074 u64 64),Z6666,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4189 u90 90),(R (R Z7500 u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R u96 Z1530 96),Z4925,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2498,(R Z5735 u103 103),Z2498,Z2498⟩,⟨Z3382,(R Z6825 u46 46),Z3382,Z3382⟩⟩,⟨⟨Z760,Z4404,(R (R Z7682 u46 46) u47 47),Z760⟩,⟨(R u4 Z1834 4),(R Z5072 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2710 120),(R (R Z6098 u64 64) u128 128),(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3595,(R (R Z6981 u64 64) u128 128),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R (R Z7036 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z4506,(R Z7735 u95 95),(R u65 Z845 65)⟩,⟨(R u117 Z1907 117),(R (R Z5127 u86 86) u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2744 117),Z6174,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3862,Z7202,(R u1 Z180 1)⟩,⟨Z1088,Z4729,Z1088,Z1088⟩,⟨(R u106 Z2173 106),Z5284,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2937 121),Z6454,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4068,(R (R Z7392 u46 46) u47 47),(R u65 Z421 65)⟩,⟨(R u27 Z1353 27),(R Z4846 u78 78),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u106 Z2279 106),Z5552,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z6722 u95 95),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z655,Z4246,Z7567,Z655⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z4968 u103 103),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2602,Z5840,Z2602,Z2602⟩,⟨Z3451,(R (R Z6868 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3726,(R (R Z7081 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,(R Z4547 u103 103),(R (R (R Z7781 u64 64) u95 95) u128 128),Z917⟩,⟨Z1961,(R Z5163 u86 86),Z1961,Z1961⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6254,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z249,Z3885,(R Z7239 u95 95),Z249⟩,⟨Z1151,(R Z4750 u78 78),Z1151,Z1151⟩,⟨Z2189,(R Z5337 u90 90),Z2189,Z2189⟩,⟨(R u121 Z2973 121),Z6526,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z512 27),(R (R Z4126 u86 86) u90 90),(R (R Z7443 u64 64) u128 128),(R u27 Z512 27)⟩,⟨Z1447,(R Z4883 u78 78),Z1447,Z1447⟩,⟨Z2388,Z5580,Z2388,Z2388⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6755 u95 95),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z710,(R Z4291 u90 90),(R Z7599 u95 95),Z710⟩,⟨(R u106 Z1743 106),(R Z5009 u103 103),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2658,Z5966,Z2658,Z2658⟩,⟨Z3524,Z6910,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3776,(R Z7133 u46 46),(R u4 Z145 4)⟩,⟨(R u4 Z980 4),Z4616,Z7810,(R u4 Z980 4)⟩,⟨Z1984,(R Z5194 u90 90),Z1984,Z1984⟩,⟨(R u117 Z2845 117),Z6326,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z329 u103 103),(R Z3984 u78 78),(R Z7279 u46 46),(R Z329 u103 103)⟩,⟨Z1182,(R (R Z4773 u78 78) u103 103),Z1182,Z1182⟩,⟨Z2225,(R Z5385 u90 90),Z2225,Z2225⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4169 u86 86),(R Z7476 u47 47),(R u4 Z561 4)⟩,⟨(R Z1499 u95 95),(R (R Z4905 u86 86) u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5696,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3351,Z6793,Z3351,Z3351⟩⟩,⟨⟨Z742,Z4374,(R (R Z7651 u64 64) u128 128),Z742⟩,⟨(R Z1813 u103 103),Z5049,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2693 120),Z6033,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3570,Z6946,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3805,(R (R Z7162 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),Z4683,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z1016 68)⟩,⟨(R Z2078 u103 103),Z5233,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2917 57),(R Z6390 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4024 u78 78),(R (R Z7331 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4797 u78 78) u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2248,(R Z5417 u90 90),Z2248,Z2248⟩,⟨Z3087,(R Z6678 u47 47),Z3087,Z3087⟩⟩,⟨⟨Z602,Z4198,Z7512,Z602⟩,⟨(R u27 Z1566 27),Z4931,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2506 u128 128),(R Z5745 u103 103),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3388,Z6834,Z3388,Z3388⟩⟩,⟨⟨(R Z779 u32 32),Z4416,(R Z7688 u95 95),(R Z779 u32 32)⟩,⟨(R u68 Z1848 68),(R (R Z5079 u86 86) u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),Z6110,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3632,(R (R Z6991 u64 64) u128 128),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R (R Z7052 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z859,(R Z4520 u103 103),(R Z7739 u95 95),Z859⟩,⟨Z1937,(R Z5135 u86 86),Z1937,Z1937⟩,⟨(R u117 Z2749 117),Z6190,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3873,(R (R Z7214 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1097,(R (R Z4733 u78 78) u86 86),Z1097,Z1097⟩,⟨(R u106 Z2177 106),Z5297,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2941 121),Z6470,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4097,Z7399,(R u65 Z428 65)⟩,⟨(R u27 Z1365 27),(R (R Z4852 u78 78) u103 103),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u106 Z2284 106),Z5557,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z6730 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨Z663,Z4252,Z7576,Z663⟩,⟨(R u65 Z1692 65),Z4977,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2609,Z5850,Z2609,Z2609⟩,⟨Z3456,(R (R Z6877 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3733,(R Z7098 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨Z947,(R Z4552 u103 103),(R (R (R Z7790 u64 64) u95 95) u128 128),Z947⟩,⟨Z1965,(R Z5175 u86 86),Z1965,Z1965⟩,⟨(R u117 Z2787 117),Z6273,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z277 u86 86),(R Z3910 u90 90),(R Z7248 u95 95),(R Z277 u86 86)⟩,⟨Z1156,(R (R Z4756 u78 78) u86 86),Z1156,Z1156⟩,⟨(R Z2210 u47 47),(R Z5354 u90 90),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6538,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4135 u86 86),(R Z7453 u95 95),(R Z540 u91 91)⟩,⟨(R Z1470 u61 61),(R Z4888 u78 78),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2434,(R Z5660 u103 103),Z2434,Z2434⟩,⟨(R (R Z3259 u95 95) u128 128),Z6769,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z717,(R Z4296 u90 90),(R (R (R Z7604 u64 64) u95 95) u128 128),Z717⟩,⟨(R u106 Z1752 106),Z5026,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2662,Z5982,Z2662,Z2662⟩,⟨Z3533,(R Z6923 u95 95),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3783,(R Z7139 u95 95),(R u4 Z149 4)⟩,⟨(R u4 Z987 4),Z4652,(R (R Z7827 u46 46) u47 47),(R u4 Z987 4)⟩,⟨(R Z2003 u47 47),(R Z5201 u90 90),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u120 Z2895 120),Z6342,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z334,(R Z3994 u78 78),(R (R Z7287 u46 46) u47 47),Z334⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z4779 u78 78),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2232,(R Z5397 u90 90),Z2232,Z2232⟩,⟨(R u121 Z3036 121),Z6634,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4178 u86 86),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1507,(R Z4912 u86 86),Z1507,Z1507⟩,⟨Z2482,Z5706,Z2482,Z2482⟩,⟨Z3357,Z6798,Z3357,Z3357⟩⟩,⟨⟨(R Z752 u95 95),(R Z4379 u103 103),(R Z7658 u95 95),(R Z752 u95 95)⟩,⟨(R Z1817 u103 103),(R (R Z5057 u86 86) u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2699 120),Z6050,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3578,Z6964,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3823,Z7175,(R u68 Z165 68)⟩,⟨(R u53 Z1030 53),Z4689,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u57 (R u45 Z2102 45) 57),Z5252,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u57 Z2922 57),Z6402,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4029 u78 78),(R Z7344 u95 95),(R u68 Z372 68)⟩,⟨Z1302,(R Z4817 u78 78),Z1302,Z1302⟩,⟨(R Z2266 u42 42),Z5526,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3094,(R (R Z6690 u46 46) u47 47),Z3094,Z3094⟩⟩,⟨⟨(R u45 Z615 45),(R Z4209 u103 103),(R Z7528 u47 47),(R u45 Z615 45)⟩,⟨(R u27 Z1570 27),Z4936,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5752 u103 103),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3415,(R Z6844 u46 46),Z3415,Z3415⟩⟩,⟨⟨(R u96 Z790 96),(R Z4469 u103 103),(R Z7699 u95 95),(R u96 Z790 96)⟩,⟨(R u68 Z1857 68),(R (R Z5085 u86 86) u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),Z6126,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3639,(R (R Z7006 u47 47) u95 95),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3692,(R Z7059 u95 95),(R u65 Z28 65)⟩,⟨Z879,(R Z4530 u103 103),(R (R Z7758 u64 64) u128 128),Z879⟩,⟨(R Z1948 u46 46),(R (R Z5142 u86 86) u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2753,Z6214,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z212 65),Z3877,(R Z7224 u47 47),(R u65 Z212 65)⟩,⟨Z1101,(R Z4739 u78 78),Z1101,Z1101⟩,⟨(R u106 Z2181 106),Z5311,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2945 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z440,Z4113,(R Z7414 u95 95),Z440⟩,⟨(R u27 Z1396 27),(R (R Z4857 u78 78) u103 103),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u45 Z2313 45),Z5569,(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨(R Z3206 u128 128),Z6736,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4266 u90 90),Z7580,(R Z675 u46 46)⟩,⟨Z1712,Z4995,Z1712,Z1712⟩,⟨Z2623,Z5856,Z2623,Z2623⟩,⟨Z3467,(R Z6892 u95 95),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3739,(R Z7114 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨Z966,Z4598,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z966⟩,⟨Z1969,(R Z5180 u86 86),Z1969,Z1969⟩,⟨(R u53 Z2819 53),Z6294,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z301,Z3970,(R (R Z7261 u46 46) u95 95),Z301⟩,⟨Z1165,(R (R Z4762 u78 78) u86 86),Z1165,Z1165⟩,⟨Z2216,(R Z5362 u90 90),Z2216,Z2216⟩,⟨(R u57 Z3001 57),Z6550,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4145 u86 86) u103 103),(R (R Z7457 u46 46) u95 95),(R Z545 u91 91)⟩,⟨Z1478,(R Z4893 u78 78),Z1478,Z1478⟩,⟨(R (R Z2449 u103 103) u109 109),Z5675,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3319,(R (R Z6778 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R Z730 u47 47),(R Z4304 u90 90),(R (R Z7627 u46 46) u47 47),(R Z730 u47 47)⟩,⟨Z1782,Z5037,Z1782,Z1782⟩,⟨Z2668,(R Z5994 u95 95),Z2668,Z2668⟩,⟨Z3543,Z6933,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3789,(R Z7143 u95 95),(R u4 Z153 4)⟩,⟨(R u68 Z1002 68),Z4664,Z7835,(R u68 Z1002 68)⟩,⟨Z2052,(R Z5207 u90 90),Z2052,Z2052⟩,⟨(R (R u120 Z2906 120) u128 128),Z6358,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4004 u78 78),Z7297,(R u4 Z341 4)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R (R Z4785 u78 78) u90 90),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2236,(R Z5403 u90 90),Z2236,Z2236⟩,⟨Z3052,(R (R Z6652 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z583 68),(R Z4185 u86 86),Z7491,(R u68 Z583 68)⟩,⟨Z1517,(R Z4919 u86 86),Z1517,Z1517⟩,⟨Z2489,(R Z5720 u103 103),Z2489,Z2489⟩,⟨Z3375,(R Z6809 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R Z756 u95 95),Z4396,(R (R Z7672 u64 64) u128 128),(R Z756 u95 95)⟩,⟨(R u4 Z1827 4),(R Z5067 u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2704 120),Z6074,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3589,(R (R Z6970 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3837,(R (R Z7187 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u117 Z1062 117),Z4702,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2123 121),(R Z5261 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6418,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4040 u78 78),(R (R Z7361 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1311,(R Z4823 u78 78),Z1311,Z1311⟩,⟨(R u106 Z2270 106),Z5531,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3101 u128 128),(R (R (R Z6706 u47 47) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z646 u78 78),Z4220,(R Z7533 u95 95),(R Z646 u78 78)⟩,⟨(R u96 Z1643 96),(R Z4943 u90 90),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2574,Z5801,Z2574,Z2574⟩,⟨Z3422,(R Z6850 u95 95),Z3422,Z3422⟩⟩,⟨⟨(R u96 Z794 96),Z4486,(R Z7715 u47 47),(R u96 Z794 96)⟩,⟨(R u68 Z1863 68),(R (R Z5104 u86 86) u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6142,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3645,(R (R Z7015 u64 64) u128 128),Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38354 ok38354)
