import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s41587 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522869) (lf 140750106181670) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1035945568885194780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 9372026966613175435342) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958091) (lf 140754334580840) (lf 1958091) (lf 1958091))) (node (node (lf 7379454317793767374980) (lf 3342687) (lf 17181409360) (lf 7379454317793767374980)) (node (lf 11068262641749675245580) (lf 112162266251316) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232238784527) (lf 124803965648908) (lf 52232238784527) (lf 52232238784527)) (node (lf 958563) (lf 6493974567954688507918) (lf 958563) (lf 958563))) (node (node (lf 1812111379) (lf 1026915281966759980) (lf 1812111379) (lf 1812111379)) (node (lf 11363716797751741415444) (lf 139654889193596) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1108004270019068102) (lf 1022425977399590938) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1007707) (lf 7305766418486741418004) (lf 1007707) (lf 1007707))) (node (node (lf 14563942553) (lf 125353251864660) (lf 14563942553) (lf 14563942553)) (node (lf 103916332548268) (lf 8855419042361449857082) (lf 103916332548268) (lf 103916332548268)) (node (lf 134705812644037) (lf 140752723509296) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326217) (lf 120956614475802) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204359) (lf 3195205) (lf 990896383437815856) (lf 1204359)) (node (lf 1368103) (lf 112161729380396) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 1135033558256894036) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 1153003977374351372) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476885643) (lf 3539307) (lf 1153049060707205182) (lf 11476885643)) (node (lf 130304007577741) (lf 126456320278586) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434569) (lf 124809334865934) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023651) (lf 990899679691046926) (lf 2023651) (lf 2023651))) (node (node (lf 46732801122323) (lf 688135) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424645268) (lf 963869282075836468) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765696389844703002698) (lf 124805307826208) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141304224653533) (lf 140747421237268) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 981886983751221386) (lf 11543085084) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1441185969377509408) (lf 9371873843126332932172) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 135805324288199) (lf 124809066807384) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326229) (lf 846777895753285664) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1351813) (lf 3178833) (lf 1044956071641022512) (lf 1351813)) (node (lf 3825606697) (lf 8855274919476792344620) (lf 3825606697) (lf 3825606697)) (node (lf 13893198019) (lf 9372026971011221946454) (lf 13893198019) (lf 13893198019)) (node (lf 7584211023) (lf 846777894411108364) (lf 7584211023) (lf 7584211023))) (node (node (lf 918813498284261508) (lf 3408249) (lf 990910678565584966) (lf 918813498284261508)) (node (lf 11216124826914660876304) (lf 125358150811726) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134467) (lf 124804502519828) (lf 14430134467) (lf 14430134467)) (node (lf 8389566517) (lf 990874391325884436) (lf 8389566517) (lf 8389566517))) (node (node (lf 1252013892092182534) (lf 16912523388) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1107989974287270038) (lf 9371981916323250487348) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 138553297944780) (lf 124809335046180) (lf 138553297944780) (lf 138553297944780)) (node (lf 14093884496544902398014) (lf 891816090379272214) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819062935) (lf 1026919677798285340) (lf 12819062935) (lf 12819062935)) (node (lf 46734143692867) (lf 8855464088253328293964) (lf 46734143692867) (lf 46734143692867)) (node (lf 7584161865) (lf 124807723860036) (lf 7584161865) (lf 7584161865)) (node (lf 3277089) (lf 1153025968949411872) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598057) (lf 3178841) (lf 140749837041720) (lf 598057)) (node (lf 3020251147) (lf 1080958476085788716) (lf 3020251147) (lf 3020251147)) (node (lf 121509793849485) (lf 9372081021903331885156) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312605488510992432) (lf 140746884251660) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435957263) (lf 3383707) (lf 140753059414120) (lf 5435957263)) (node (lf 1482931) (lf 138552827412566) (lf 1482931) (lf 1482931)) (node (lf 52232775721031) (lf 1022425977131155478) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783959) (lf 846767999343181844) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410071) (lf 102263641767994) (lf 3825410071) (lf 3825410071)) (node (lf 11585104751532957909034) (lf 8486430117691059191866) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17181638816) (lf 140752723427366) (lf 17181638816) (lf 17181638816)) (node (lf 3187075) (lf 846764701210902554) (lf 3187075) (lf 3187075))) (node (node (lf 2617548835) (lf 963883575726948380) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 8412679181188222074958) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 127558583386192) (lf 892971) (lf 892971)) (node (lf 3391789) (lf 1153012775078117412) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548871) (lf 3473723) (lf 990893084902883376) (lf 548871)) (node (lf 99517413499043) (lf 1080983764853276700) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 1080981565829988436) (lf 1646665) (lf 1646665)) (node (lf 2056395) (lf 990869992742436876) (lf 2056395) (lf 2056395))) (node (node (lf 2885787659) (lf 3424613) (lf 14765490270) (lf 2885787659)) (node (lf 11068532859376786243596) (lf 119858847760436) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100949364644900102929465358) (lf 1044959917515800588) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974931) (lf 1153011674090078222) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 1144008872278605868) (lf 10134659219) (lf 10134659219)) (node (lf 134702859493557) (lf 8043618184630142189620) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108004270018969750) (lf 124804905287706) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2056411) (lf 1153025968144105492) (lf 2056411) (lf 2056411))) (node (node (lf 50029725442067) (lf 1080981565829988357) (lf 50029725442067) (lf 50029725442067)) (node (lf 138551150149804) (lf 9298185936127558189114) (lf 138551150149804) (lf 138551150149804)) (node (lf 9003074085041039229124) (lf 1022424879901212728) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260685) (lf 140752253567002) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3342661) (lf 8560172052492199690288) (lf 1597579)) (node (lf 11342766243) (lf 119858310889516) (lf 11342766243) (lf 11342766243)) (node (lf 15638143177) (lf 1144052852273938516) (lf 15638143177) (lf 15638143177)) (node (lf 16980517101) (lf 6125039685380314759180) (lf 16980517101) (lf 16980517101))) (node (node (lf 24740957921293) (lf 3441009) (lf 1044942872669454404) (lf 24740957921293)) (node (lf 6936768500368374268044) (lf 113263388508236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901283135817486237712) (lf 140752723230734) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056403) (lf 120955809169422) (lf 2056403) (lf 2056403))) (node (node (lf 83417800140907063963435012) (lf 14362001415) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819308711) (lf 1144013269855010868) (lf 12819308711) (lf 12819308711)) (node (lf 104576584825607806998102042) (lf 124805307940896) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139104664527037) (lf 6789122477532624715798) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 18143888187405) (lf 13690830876) (lf 18143888187405) (lf 18143888187405)) (node (lf 175925618933792) (lf 1035940071327039564) (lf 175925618933792) (lf 175925618933792)) (node (lf 9076870068535266394310) (lf 127558584074344) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277079) (lf 8560118000500578123808) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3293521) (lf 1153049059767681072) (lf 319495)) (node (lf 11879653543) (lf 7896125292435443646508) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 9298185953719744233562) (lf 14698504331) (lf 14698504331)) (node (lf 16175194343) (lf 103363488907276) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 3506553) (lf 120960775290960) (lf 1171471)) (node (lf 131953275011240) (lf 139651802185806) (lf 131953275011240) (lf 131953275011240)) (node (lf 981902380672499858) (lf 138003474448404) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549861) (lf 1153006176934510612) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893331) (lf 17046741118) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 7600977394952135344186) (lf 1515577) (lf 1515577)) (node (lf 69825364418639) (lf 140754334023716) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304358887615) (lf 140750106050582) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 87971266216078) (lf 102260219002908) (lf 87971266216078) (lf 87971266216078)) (node (lf 55531042086981) (lf 9298194953222417596492) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789404873) (lf 140754334285892) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195173) (lf 1153029267484344352) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384583) (lf 3342681) (lf 140749837156408) (lf 1384583)) (node (lf 11611234467) (lf 9298122878036193493036) (lf 11611234467) (lf 11611234467)) (node (lf 1062970472097464516) (lf 9372081028500401651824) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 141303419363561) (lf 140752253452300) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3288604689) (lf 3506559) (lf 3288604689) (lf 3288604689)) (node (lf 1532083) (lf 131956025983066) (lf 1532083) (lf 1532083)) (node (lf 52232641372183) (lf 124809334931478) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023639) (lf 1153018271562596372) (lf 2023639) (lf 2023639))) (node (node (lf 5972893717) (lf 1080976068271767557) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559963) (lf 963872580610719802) (lf 105016045559963) (lf 105016045559963)) (node (lf 811043) (lf 103365905178672) (lf 811043) (lf 811043)) (node (lf 3293443) (lf 846773497304055834) (lf 3293443) (lf 3293443))) (node (node (lf 3422904355) (lf 1080977167783411740) (lf 3422904355) (lf 3422904355)) (node (lf 98530627489893313900199942) (lf 9371909873022863589454) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 124809066037336) (lf 909355) (lf 909355)) (node (lf 3522861) (lf 8560081973902582349860) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286739) (lf 3309887) (lf 882808892869345328) (lf 286739)) (node (lf 125905692598437) (lf 1144039658134208540) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047028807) (lf 1035947767908483156) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 7231790286609372577804) (lf 1941613) (lf 1941613))) (node (node (lf 5033385995) (lf 3359079) (lf 140753059151976) (lf 5033385995)) (node (lf 103915460059301) (lf 138550545711156) (lf 103915460059301) (lf 103915460059301)) (node (lf 130855776895174) (lf 1022399588314824718) (lf 130855776895174) (lf 130855776895174)) (node (lf 679987) (lf 990888684574605326) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 12483338298) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 8043699249423435006004) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385289) (lf 1022407286104293408) (lf 5973385289) (lf 5973385289)) (node (lf 1711436586065756268) (lf 1153029266679037972) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 50031738707979) (lf 1144031962022789206) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564859) (lf 9372080998813587701818) (lf 1564859) (lf 1564859)) (node (lf 9003074083391570215076) (lf 124809335210040) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244303) (lf 1153012774809681952) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 1153030368069730352) (lf 7158066364012550996100)) (node (lf 1384489) (lf 138550008840236) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 9371927891819419615318) (lf 6107537483) (lf 6107537483)) (node (lf 15906676941) (lf 990879888347234316) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000833945388945089052676) (lf 3359091) (lf 1153040265016705092) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 125358016593996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 1022405086275698708) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 120955809284110) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516071190675) (lf 14630469639) (lf 99516071190675) (lf 99516071190675)) (node (lf 16577405095) (lf 8855401024664405458996) (lf 16577405095) (lf 16577405095)) (node (lf 1126020867820241050) (lf 1022408385884373028) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 9445872513900345131196) (lf 990882088041611286) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1279039888305586188) (lf 14630469660) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13356277955) (lf 8043744298613848326220) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 1022424880303865918) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195163) (lf 103364831084576) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1368199) (lf 3424597) (lf 140750106329144) (lf 1368199)) (node (lf 12416524453) (lf 7896134299634698403884) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 9371981937213971415130) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 1044938477039058956) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 3375485) (lf 127558113624144) (lf 9731956875)) (node (lf 1080961228892078224) (lf 15435874388) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48933972254741) (lf 140754333892628) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 7969714097152671875092) (lf 2023543) (lf 2023543))) (node (node (lf 14429659287) (lf 1035926879268028468) (lf 14429659287) (lf 14429659287)) (node (lf 466969) (lf 8412634134196832010298) (lf 466969) (lf 466969)) (node (lf 17248788697) (lf 138001327112230) (lf 17248788697) (lf 17248788697)) (node (lf 1153061709118554302) (lf 1153029266813255702) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 104463940632718) (lf 927853678659469340) (lf 104463940632718) (lf 104463940632718)) (node (lf 97926681115943860034904068) (lf 9372081008709192351820) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1080992019110461640) (lf 124807858077766) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3326245) (lf 1044923081460154400) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1384581) (lf 3473755) (lf 120959433932868) (lf 1384581)) (node (lf 12550758539) (lf 9298140892434703007788) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 1022407284762116108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419314353) (lf 990873291411587086) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10805715087) (lf 1089564) (lf 10805715087) (lf 10805715087)) (node (lf 12550824083) (lf 131956697071716) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038389123694614) (lf 140752723296278) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7047159865) (lf 1153022669609173012) (lf 7047159865) (lf 7047159865))) (node (node (lf 10268893333) (lf 963883579015348302) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029082) (lf 1135009369000935482) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859747) (lf 124806381568048) (lf 1859747) (lf 1859747)) (node (lf 3514795) (lf 990893083426488346) (lf 3514795) (lf 3514795))) (node (node (lf 12013838499) (lf 119852807913500) (lf 12013838499) (lf 12013838499)) (node (lf 118211393167559) (lf 9371927887421373104206) (lf 118211393167559) (lf 118211393167559)) (node (lf 109412288176133264657432618) (lf 15235514462) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227955) (lf 140748494864420) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 120958896963632) (lf 1204357)) (node (lf 8412490009117514285188) (lf 1135039055815114780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973352521) (lf 1080989262411497556) (lf 5973352521) (lf 5973352521)) (node (lf 7584194605) (lf 5903633720499123699724) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624254603) (lf 3506535) (lf 140750239694910) (lf 13624254603)) (node (lf 97318390243469) (lf 12482936890) (lf 97318390243469) (lf 97318390243469)) (node (lf 130855776862350) (lf 1022413881966198798) (lf 130855776862350) (lf 130855776862350)) (node (lf 2007267) (lf 103363623125006) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 13825515598) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 8043708256622689763380) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384921) (lf 124807187529760) (lf 14564384921) (lf 14564384921)) (node (lf 208915598835820) (lf 990910675210141716) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 12550627467) (lf 1144039658134208519) (lf 12550627467) (lf 12550627467)) (node (lf 4228325425) (lf 8412643151291691417676) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563847118798886) (lf 140754334187576) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178773) (lf 7969786161343779700768) (lf 3178773) (lf 3178773)))) (node (node (node (lf 303109) (lf 3457357) (lf 990910677089189936) (lf 303109)) (node (lf 7046766631) (lf 9371756731943835041836) (lf 7046766631) (lf 7046766631)) (node (lf 13893214411) (lf 8855473100950141190230) (lf 13893214411) (lf 13893214411)) (node (lf 15906480301) (lf 846773496364531724) (lf 15906480301) (lf 15906480301))) (node (node (lf 112709673787531) (lf 3506547) (lf 140750642462788) (lf 112709673787531)) (node (lf 3288702993) (lf 139651667968076) (lf 3288702993) (lf 3288702993)) (node (lf 6107619411) (lf 124807187431444) (lf 6107619411) (lf 6107619411)) (node (lf 958549) (lf 5903633724897170210836) (lf 958549) (lf 958549))) (node (node (lf 98966046916740) (lf 15301640199) (lf 98966046916740) (lf 98966046916740)) (node (lf 12819161239) (lf 9298140896832749518900) (lf 12819161239) (lf 12819161239)) (node (lf 14832853197) (lf 1022424878559035428) (lf 14832853197) (lf 14832853197)) (node (lf 2089087) (lf 990888685111476246) (lf 2089087) (lf 2089087))) (node (node (lf 10805764239) (lf 16912449564) (lf 10805764239) (lf 10805764239)) (node (lf 14161600707) (lf 8486484170782192386124) (lf 14161600707) (lf 14161600707)) (node (lf 7047274537) (lf 124807723745348) (lf 7047274537) (lf 7047274537)) (node (lf 3522845) (lf 1044938478381236256) (lf 3522845) (lf 3522845)))) (node (node (node (lf 335889) (lf 3359063) (lf 990899682509619256) (lf 335889)) (node (lf 15637881001) (lf 963864884029325356) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531386380) (lf 9298194966416557129828) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129856913457) (lf 882782499087351820) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187857) (lf 3473789) (lf 1044956074325377112) (lf 1187857)) (node (lf 3557187603) (lf 119861129461846) (lf 3557187603) (lf 3557187603)) (node (lf 102762974708232082422267924) (lf 124807187447830) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800679) (lf 846766899831537684) (lf 8523800679) (lf 8523800679))) (node (node (lf 1761431) (lf 918836587625283642) (lf 1761431) (lf 1761431)) (node (lf 1531963) (lf 927843783457488954) (lf 1531963) (lf 1531963)) (node (lf 17181671640) (lf 1130522264866586662) (lf 17181671640) (lf 17181671640)) (node (lf 17249067249) (lf 1044956069896192022) (lf 17249067249) (lf 17249067249))) (node (node (lf 1297054836503805968) (lf 1080976068271767580) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8412634141899923931268) (lf 1080977167783460942) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992018976014504) (lf 138003205521488) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3309863) (lf 140752253616160) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646737) (lf 3244383) (lf 108864268386374) (lf 1646737)) (node (lf 26941055131661) (lf 8855473077860397006892) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232238784587) (lf 124807187365900) (lf 52232238784587) (lf 52232238784587)) (node (lf 1153054011731837104) (lf 990874390923231246) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 11879587985) (lf 139646432673799) (lf 11879587985) (lf 11879587985)) (node (lf 29140480991253) (lf 138553901154406) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 1022413882771505178) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338057388088) (lf 120958896734228) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10805780629) (lf 1144027563976278094) (lf 10805780629) (lf 10805780629)) (node (lf 103916399665325) (lf 8855401027962940342330) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076773038304280612) (lf 138003474677808) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211529) (lf 120958896783386) (lf 3211529) (lf 3211529))) (node (node (lf 55528357404707) (lf 138546787287068) (lf 55528357404707) (lf 55528357404707)) (node (lf 127007486173379) (lf 8855473096552094679118) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941707) (lf 127558583386206) (lf 1941707) (lf 1941707)) (node (lf 3391797) (lf 846773498109362214) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 846777896827027504) (lf 155653)) (node (lf 88255274414891845003001860) (lf 1080981565829988380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 981902372551442516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958059) (lf 5903597691702104670220) (lf 1958059) (lf 1958059))) (node (node (lf 1138699) (lf 3514795) (lf 120960776110168) (lf 1138699)) (node (lf 11068532859376786292772) (lf 113261777895476) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232104501263) (lf 1022435872064864268) (lf 52232104501263) (lf 52232104501263)) (node (lf 958547) (lf 720654011073822734) (lf 958547) (lf 958547))) (node (node (lf 1812127763) (lf 1035922481221517356) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 7600896326860307644468) (lf 101716973740197) (lf 101716973740197)) (node (lf 972895731106496662) (lf 124804905173018) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1007675) (lf 7969849205141493235732) (lf 1007675) (lf 1007675))) (node (node (lf 14564139161) (lf 139646903238740) (lf 14564139161) (lf 14564139161)) (node (lf 1135011022429913260) (lf 9298140900131284402234) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 134705812644005) (lf 140754334122032) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178765) (lf 140747823775770) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3227973) (lf 8560145030894435418160) (lf 1597575)) (node (lf 1324080283297005574) (lf 113261241024556) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 15638012103) (lf 1144040757645852756) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 846761401736445964) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624369291) (lf 3285391) (lf 8560181070686570725444) (lf 13624369291)) (node (lf 103915460010125) (lf 131953878499386) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434513) (lf 138003474399246) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023635) (lf 1153029266276384782) (lf 2023635) (lf 2023635))) (node (node (lf 29139004497941) (lf 1106004) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819308723) (lf 981883680853753908) (lf 12819308723) (lf 12819308723)) (node (lf 12765696389844703002650) (lf 1022435873407041568) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304224653501) (lf 1153049057888632852) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 18143888236565) (lf 1144008871808172060) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926021652528) (lf 963882476215369804) (lf 175926021652528) (lf 175926021652528)) (node (lf 135805324288167) (lf 138003206340696) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162391) (lf 828750297735561248) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1613957) (lf 3211601) (lf 140752253747248) (lf 1613957)) (node (lf 7046832169) (lf 9371783753541599313964) (lf 7046832169) (lf 7046832169)) (node (lf 14698537163) (lf 9372081014206750490710) (lf 14698537163) (lf 14698537163)) (node (lf 8523735143) (lf 990893082486964236) (lf 8523735143) (lf 8523735143))) (node (node (lf 7527046280383705464964) (lf 3424633) (lf 120959567380550) (lf 7527046280383705464964)) (node (lf 132503030833321) (lf 126457662455886) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134419) (lf 1022435872601735188) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 1153003977911222292) (lf 7852564565) (lf 7852564565))) (node (node (lf 10256777027746147745798) (lf 16912449543) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107986675349635222) (lf 9298239976024551850036) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 52232909938767) (lf 124805576376356) (lf 52232909938767) (lf 52232909938767)) (node (lf 14093884496544365527102) (lf 972880883672088598) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12819062927) (lf 1035926877187244060) (lf 12819062927) (lf 12819062927)) (node (lf 55530505150531) (lf 9298185946023162839116) (lf 55530505150531) (lf 55530505150531)) (node (lf 7584161833) (lf 138001863393348) (lf 7584161833) (lf 7584161833)) (node (lf 3326241) (lf 882793493264105504) (lf 3326241) (lf 3326241)))) (node (node (node (lf 79791760605869320014184452) (lf 3211609) (lf 990910677626060856) (lf 79791760605869320014184452)) (node (lf 3959775267) (lf 1135001672419541036) (lf 3959775267) (lf 3959775267)) (node (lf 121509793800333) (lf 9298240003512342544486) (lf 121509793800333) (lf 121509793800333)) (node (lf 111225344864161882050265136) (lf 990910674673270796) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2214731789) (lf 3408255) (lf 140753058463838) (lf 2214731789)) (node (lf 12550840499) (lf 139652339056726) (lf 12550840499) (lf 12550840499)) (node (lf 65427317923927) (lf 124804636737558) (lf 65427317923927) (lf 65427317923927)) (node (lf 2089207) (lf 846773496901402644) (lf 2089207) (lf 2089207))) (node (node (lf 5972893719) (lf 1026922978682372154) (lf 5972893719) (lf 5972893719)) (node (lf 11585104751532957909018) (lf 8855364999165921312826) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 827491) (lf 1022418282294476848) (lf 827491) (lf 827491)) (node (lf 3195139) (lf 990879889286758426) (lf 3195139) (lf 3195139))) (node (node (lf 2885984291) (lf 981897974504865820) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 8486466157483194499150) (lf 56630151028807) (lf 56630151028807)) (node (lf 909411) (lf 17181728848) (lf 909411) (lf 909411)) (node (lf 3440941) (lf 6789194542823244169252) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 8560118009296671146032) (lf 155659)) (node (lf 125905692565667) (lf 1144034160575987740) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528773) (lf 1135024762163740756) (lf 4899528773) (lf 4899528773)) (node (lf 2056363) (lf 1152999579327774732) (lf 2056363) (lf 2056363))) (node (node (lf 5033271307) (lf 3457381) (lf 127558114312296) (lf 5033271307)) (node (lf 97318390292645) (lf 125356405981236) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644899552838074382) (lf 140752723214348) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974899) (lf 1153012773601722382) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 1144008872412823596) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 9371783757939645825076) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 137999044821018) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056379) (lf 990899680093700116) (lf 2056379) (lf 2056379))) (node (node (lf 32437539397643) (lf 1080981565829988359) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564735) (lf 9371972912422530613306) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 1022425979412856888) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326221) (lf 140747823890458) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3162439) (lf 1153029268558086192) (lf 1335443)) (node (lf 15503532199) (lf 125355869110316) (lf 15503532199) (lf 15503532199)) (node (lf 1044953874296258756) (lf 8412697199984778100822) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175177933) (lf 6493974566855176880140) (lf 16175177933) (lf 16175177933))) (node (node (lf 42333143965709) (lf 3457393) (lf 140750642348100) (lf 42333143965709)) (node (lf 8707709976289488486564) (lf 13690896460) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716465226540220432) (lf 140754333843470) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1859795) (lf 140747018469390) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 14362402902) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819308695) (lf 8043744285419708792884) (lf 12819308695) (lf 12819308695)) (node (lf 121510733439131) (lf 1044959918857977888) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664395965) (lf 7969714098252183502870) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1279039888305635348) (lf 13825064988) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1597507) (lf 1080976068271833164) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 17181409379) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293463) (lf 1153022670414479392) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3342673) (lf 103366441697336) (lf 581639)) (node (lf 12416524455) (lf 8043699245025388494892) (lf 12416524455) (lf 12416524455)) (node (lf 8043708269824413548682) (lf 9371972930014716657754) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114734831) (lf 972880883000999948) (lf 17114734831) (lf 17114734831))) (node (node (lf 1215980696489771014) (lf 3539321) (lf 1044953867785797712) (lf 1215980696489771014)) (node (lf 1080961228892078224) (lf 14362001492) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48933972369477) (lf 124804502634516) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980549813) (lf 6051252713483388846100) (lf 16980549813) (lf 16980549813))) (node (node (lf 118207768879251) (lf 17046683655) (lf 118207768879251) (lf 118207768879251)) (node (lf 466997) (lf 918836584202731578) (lf 466997) (lf 466997)) (node (lf 1576312102422495310) (lf 1022413883576811558) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 1153061709118619886) (lf 8560145016600784257046) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 104464343318678) (lf 963872580610506780) (lf 104464343318678) (lf 104464343318678)) (node (lf 97926090784102505085681668) (lf 9371981929517390020684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789404841) (lf 124807857963078) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227941) (lf 990900780410650656) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646727) (lf 3359067) (lf 104466221760574) (lf 1646727)) (node (lf 12550774955) (lf 9371909854331165917228) (lf 12550774955) (lf 12550774955)) (node (lf 990904631520952460) (lf 1022395190134030348) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 141303419363505) (lf 140746884366348) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5436088337) (lf 3539327) (lf 5436088337) (lf 5436088337)) (node (lf 1466531) (lf 138553095848026) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151174) (lf 138003474464790) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986815065) (lf 846777894947979284) (lf 7986815065) (lf 7986815065))) (node (node (lf 3825475609) (lf 1080976068271767559) (lf 3825475609) (lf 3825475609)) (node (lf 103916399648923) (lf 981886979388637242) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876195) (lf 138001327194160) (lf 1876195) (lf 1876195)) (node (lf 3326211) (lf 990888685379911706) (lf 3326211) (lf 3326211))) (node (node (lf 87650737709102135901454371) (lf 1135020364117164060) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98531217785703672605851654) (lf 8412697195586731589710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811083) (lf 1044959922616074328) (lf 811083) (lf 811083)) (node (lf 3309873) (lf 1153018272636338212) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 891816092124102704) (lf 548899)) (node (lf 125906229469349) (lf 1080990361923141660) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416069) (lf 1080983764853276756) (lf 5436416069) (lf 5436416069)) (node (lf 7584194661) (lf 990873291277369356) (lf 7584194661) (lf 7584194661))) (node (node (lf 9597722763) (lf 3408231) (lf 7969876249829001691198) (lf 9597722763)) (node (lf 95119232770189) (lf 139650057355316) (lf 95119232770189) (lf 95119232770189)) (node (lf 113813011087502) (lf 1022401787338113038) (lf 113813011087502) (lf 113813011087502)) (node (lf 111830139851395718072385586) (lf 1153018271159943182) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013723795) (lf 12482723847) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460757) (lf 9371864822732938641460) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973385241) (lf 1022408385615937568) (lf 5973385241) (lf 5973385241)) (node (lf 208915598884980) (lf 1153030366190682132) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 10404224881745549475850) (lf 1144031961552699399) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 17114325179) (lf 927853679062138956) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 124806918553656) (lf 1892455) (lf 1892455)) (node (lf 3260687) (lf 6789194540624220913696) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3342663) (lf 120958090870832) (lf 1089541)) (node (lf 2751782949) (lf 139649520484396) (lf 2751782949) (lf 2751782949)) (node (lf 6107553867) (lf 8855464093750886432854) (lf 6107553867) (lf 6107553867)) (node (lf 15906676909) (lf 1153009474932572172) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 120959433162820) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 126457528238156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 1022408384810631188) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 140752253468686) (lf 2007157) (lf 2007157))) (node (node (lf 810731505810817156) (lf 14630838362) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577405079) (lf 9371909858729212428340) (lf 16577405079) (lf 16577405079)) (node (lf 1126020867820175514) (lf 1022413883442593828) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9445872513900345000124) (lf 1153011674626949142) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10805797015) (lf 15301640220) (lf 10805797015) (lf 10805797015)) (node (lf 13624713411) (lf 9298122895628379537484) (lf 13624713411) (lf 13624713411)) (node (lf 7047274597) (lf 124807321092158) (lf 7047274597) (lf 7047274597)) (node (lf 3391773) (lf 972880884343177248) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1630343) (lf 3473749) (lf 990896383974686776) (lf 1630343)) (node (lf 15637749925) (lf 8043708252224643252268) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531386436) (lf 9298239996915272777818) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718415) (lf 140750105968652) (lf 17114718415) (lf 17114718415))) (node (node (lf 13892722831) (lf 3391869) (lf 17181671504) (lf 13892722831)) (node (lf 1466419) (lf 16107044948) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 1022405086409916438) (lf 64327403610133) (lf 64327403610133)) (node (lf 1040503) (lf 990879888884105236) (lf 1040503) (lf 1040503))) (node (node (lf 1237139) (lf 1035926879402246196) (lf 1237139) (lf 1237139)) (node (lf 12416622761) (lf 8855355991966666555450) (lf 12416622761) (lf 12416622761)) (node (lf 14832836769) (lf 1022424878693253158) (lf 14832836769) (lf 14832836769)) (node (lf 1148555360443678910) (lf 120956346040342) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1318945) (lf 112155823800348) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 963883575726997582) (lf 125907840311491) (lf 125907840311491)) (node (lf 1080992019110461608) (lf 1044959921408114758) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162407) (lf 140748226428960) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646725) (lf 3490139) (lf 1044942878306795588) (lf 1646725)) (node (lf 837764100167843978) (lf 9371927868729675431980) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062970472097415308) (lf 1022408384273760268) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1153054011731837160) (lf 1153002877996924942) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11879456911) (lf 229383) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 138553766936676) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 140754333909014) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693418338862825560) (lf 855787293226024980) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10805780631) (lf 1135020364721520718) (lf 10805780631) (lf 10805780631)) (node (lf 9224227824150619963546) (lf 1144016568389894202) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 1022435874480783408) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 1153022670011826202) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 125351037141020) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 8486529207877977800782) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958125) (lf 127558584336488) (lf 1958125) (lf 1958125)) (node (lf 3277107) (lf 140752253648932) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 103365904941104) (lf 1335429)) (node (lf 8412526037914533249156) (lf 1144046255204073500) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 1135032458745249876) (lf 7047094345) (lf 7047094345)) (node (lf 8389501029) (lf 846759202713157644) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403045515) (lf 3359083) (lf 1153040264614051902) (lf 10403045515)) (node (lf 130304007577765) (lf 117660227125306) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071970524325265550) (lf 1022424877082640398) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007251) (lf 120958896685070) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 13825531982) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 8412643138097551884340) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311374549144) (lf 1022421579755667488) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304224719085) (lf 120956211937300) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698111115) (lf 1144040757645852677) (lf 14698111115) (lf 14698111115)) (node (lf 4228325409) (lf 8486430127586663841868) (lf 4228325409) (lf 4228325409)) (node (lf 108203214782563297027211302) (lf 124807724630084) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195157) (lf 990888685782564896) (lf 3195157) (lf 3195157)))) (node (node (node (lf 565253) (lf 3490125) (lf 8560262124484747264048) (lf 565253)) (node (lf 3288670245) (lf 7527109346167288709164) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 9298194958719975735382) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 792710505600253964) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835723) (lf 3539315) (lf 1153049061109858372) (lf 112711552835723)) (node (lf 7583703085) (lf 13825114190) (lf 7583703085) (lf 7583703085)) (node (lf 6107586627) (lf 138001326964756) (lf 6107586627) (lf 6107586627)) (node (lf 958517) (lf 6789077440436839301140) (lf 958517) (lf 958517))) (node (node (lf 98966248267908) (lf 15301927012) (lf 98966248267908) (lf 98966248267908)) (node (lf 16577257623) (lf 9371927873127721943092) (lf 16577257623) (lf 16577257623)) (node (lf 16980353243) (lf 1022425978070679588) (lf 16980353243) (lf 16980353243)) (node (lf 69826438225983) (lf 1153018271696814102) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12819112087) (lf 17046683676) (lf 12819112087) (lf 12819112087)) (node (lf 14161633475) (lf 8855419052257054507084) (lf 14161633475) (lf 14161633475)) (node (lf 7584161893) (lf 1022435875822960708) (lf 7584161893) (lf 7584161893)) (node (lf 3178785) (lf 140750106132512) (lf 3178785) (lf 3178785)))) (node (node (node (lf 598033) (lf 3424599) (lf 882806688343162936) (lf 598033)) (node (lf 1400875) (lf 981879282807242796) (lf 1400875) (lf 1400875)) (node (lf 12249124496039062568972) (lf 9371981942711529554020) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856716849) (lf 1153029266142167052) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1140973581) (lf 3506557) (lf 140751984640088) (lf 1140973581)) (node (lf 3959840803) (lf 125358687682646) (lf 3959840803) (lf 3959840803)) (node (lf 12544308434414017740820) (lf 138001326981142) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523800663) (lf 7231862348601457147924) (lf 8523800663) (lf 8523800663))) (node (node (lf 1253401) (lf 927843783054671877) (lf 1253401) (lf 1253401)) (node (lf 34638576115739) (lf 7896134307331279798330) (lf 34638576115739) (lf 34638576115739)) (node (lf 14765719712) (lf 124809335062566) (lf 14765719712) (lf 14765719712)) (node (lf 17249050865) (lf 140752253534230) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319065) (lf 1135019264605519900) (lf 1319065) (lf 1319065)) (node (lf 1026930679425286276) (lf 1135020364117213262) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909421) (lf 15235514448) (lf 909421) (lf 909421)) (node (lf 3162411) (lf 140748226543648) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1384601) (lf 3277151) (lf 140750777450566) (lf 1384601)) (node (lf 24741897609229) (lf 9371981911925203976236) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232238784583) (lf 1022421578413490188) (lf 52232238784583) (lf 52232238784583)) (node (lf 1153054011731804336) (lf 1153003977508569102) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 792721505079378060) (lf 139647037456412) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 31339638464533) (lf 139653412798566) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 1022418280818081818) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693417238545760312) (lf 103364025892884) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12416393365) (lf 1144027563506122759) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021045) (lf 9298122885732774887482) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678058756990325784612) (lf 124806381682736) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3227913) (lf 103364428546074) (lf 3227913) (lf 3227913))) (node (node (lf 55528894308389) (lf 139646433132572) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044291) (lf 9298194954321929224270) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941675) (lf 17181728862) (lf 1941675) (lf 1941675)) (node (lf 3424565) (lf 8560081975002093977638) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 828759093828583472) (lf 90119)) (node (lf 88255274414894044227608580) (lf 1135024762163740700) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486466157489772093574) (lf 1026938369496236116) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859787) (lf 846754804666581004) (lf 1859787) (lf 1859787))) (node (node (lf 1006739467) (lf 3375461) (lf 118759873036376) (lf 1006739467)) (node (lf 11068532859376786292748) (lf 12080283700) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100949364644900102929465414) (lf 124809334849548) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958515) (lf 990879888481452046) (lf 958515) (lf 958515))) (node (node (lf 3422773267) (lf 1135001673023848492) (lf 3422773267) (lf 3422773267)) (node (lf 103916265447589) (lf 837768492375031860) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108004270019068054) (lf 1022435873004388378) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2072827) (lf 990896381558767636) (lf 2072827) (lf 2072827))) (node (node (lf 1269787) (lf 1026938371845161046) (lf 1269787) (lf 1269787)) (node (lf 138551150198964) (lf 9371927876426256826426) (lf 138551150198964) (lf 138551150198964)) (node (lf 128108474179749) (lf 124807187726392) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195149) (lf 990910675612794906) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3260741) (lf 1153025970023153712) (lf 1204363)) (node (lf 10847144904496058220550) (lf 11543412780) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564270277) (lf 1135039055815114836) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 990876589812301836) (lf 7315497005) (lf 7315497005))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 972885277557784644) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 138550948364346) (lf 130304812884133) (lf 130304812884133)) (node (lf 12396716465226540220488) (lf 124804099981326) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2023603) (lf 990900779202691086) (lf 2023603) (lf 2023603))) (node (node (lf 46731190542357) (lf 14362001413) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416606375) (lf 1026919677798547508) (lf 12416606375) (lf 12416606375)) (node (lf 12765696389844702937114) (lf 124809335013408) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304224522429) (lf 846761402407534614) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 18143888236557) (lf 12080021532) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926021652512) (lf 981896874993287244) (lf 175926021652512) (lf 175926021652512)) (node (lf 128108608413863) (lf 15235514556) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211543) (lf 7969822190140798730272) (lf 3211543) (lf 3211543)))) (node (node (node (lf 122887) (lf 3244369) (lf 1044931877553291312) (lf 122887)) (node (lf 7046897705) (lf 7600977387255553949740) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 8486529214475047567450) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 1153022669072302092) (lf 7449927759) (lf 7449927759))) (node (node (lf 918828891447050372) (lf 3449251) (lf 140752253927494) (lf 918828891447050372)) (node (lf 132503030833297) (lf 131955220676686) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 120956211978260) (lf 14698569923) (lf 14698569923)) (node (lf 7852564533) (lf 846761402273316884) (lf 7852564533) (lf 7852564533))) (node (node (lf 1252047977019793414) (lf 16912539772) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1107989974287171734) (lf 9372026952319524274228) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825364451415) (lf 1044959919126413348) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457101795695841518534718) (lf 120958896750614) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12819030159) (lf 1080962874132037660) (lf 12819030159) (lf 12819030159)) (node (lf 55531042021443) (lf 9371972922318135263308) (lf 55531042021443) (lf 55531042021443)) (node (lf 132506789404901) (lf 1044959921273897028) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457315) (lf 990899680899006496) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1187975) (lf 3227993) (lf 1153040264211398712) (lf 1187975)) (node (lf 3959775243) (lf 1144008871808499756) (lf 3959775243) (lf 3959775243)) (node (lf 130305886822541) (lf 9372026979807314968678) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510795824) (lf 120955675066380) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473613) (lf 3441023) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 125358956118106) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 137998776270870) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 990888684977258516) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797333) (lf 1080966174210916410) (lf 2214797333) (lf 2214797333)) (node (lf 11585104751532957843482) (lf 9298086856935755857978) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 843875) (lf 103365904982064) (lf 843875) (lf 843875)) (node (lf 3227907) (lf 1153009475872096282) (lf 3227907) (lf 3227907))) (node (node (lf 3422855203) (lf 1026933971449659420) (lf 3422855203) (lf 3422855203)) (node (lf 47834057990211) (lf 8855401038958056620110) (lf 47834057990211) (lf 47834057990211)) (node (lf 1007727) (lf 120960775381080) (lf 1007727) (lf 1007727)) (node (lf 3457325) (lf 846773497975144484) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286731) (lf 3522875) (lf 1153022671488221232) (lf 286731)) (node (lf 125906229436579) (lf 1035953265466703900) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416071) (lf 1144031961552699476) (lf 5436416071) (lf 5436416071)) (node (lf 1663147) (lf 6051198665889813790732) (lf 1663147) (lf 1663147))) (node (node (lf 1812062219) (lf 3506533) (lf 17181671612) (lf 1812062219)) (node (lf 103915728511147) (lf 126455917625396) (lf 103915728511147) (lf 103915728511147)) (node (lf 113813078204559) (lf 140754333827084) (lf 113813078204559) (lf 113813078204559)) (node (lf 811091) (lf 846773496498749454) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 12080685108) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 7600977391653600460852) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 1044959918455324698) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 882786897133862932) (lf 2072701) (lf 2072701))) (node (node (lf 50029725442059) (lf 1135024762768031830) (lf 50029725442059) (lf 50029725442059)) (node (lf 8523341883) (lf 9298239979323086733370) (lf 8523341883) (lf 8523341883)) (node (lf 8707908163813707907236) (lf 124806918438968) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162383) (lf 1153049058291286042) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3211591) (lf 891809489551409200) (lf 1597587)) (node (lf 15503515811) (lf 126455380754476) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 8855419057754612645974) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 846764700271378444) (lf 16175177901) (lf 16175177901))) (node (node (lf 42334217805837) (lf 3482023) (lf 990910678431367236) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 117661435084876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716465226540187664) (lf 1022399588717477908) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1859763) (lf 990910674807488526) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840614172431630340) (lf 14630469637) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16577454265) (lf 8412679166894570913844) (lf 16577454265) (lf 16577454265)) (node (lf 121510733373595) (lf 140752723378208) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104127525053) (lf 990879889018322966) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1279039888305635340) (lf 688156) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4765294659) (lf 1135019264605585484) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 17181728956) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326231) (lf 855787294031331360) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1171591) (lf 3375445) (lf 120958897029176) (lf 1171591)) (node (lf 15637749927) (lf 9371864818334892130348) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 8855473103149164445786) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 120958896668684) (lf 16175194319) (lf 16175194319))) (node (node (lf 9961593089371192508422) (lf 3187075) (lf 140751984590928) (lf 9961593089371192508422)) (node (lf 131953275011216) (lf 14630469716) (lf 131953275011216) (lf 131953275011216)) (node (lf 48933972369429) (lf 1044959918052671508) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443547829) (lf 6789122476433113088020) (lf 16443547829) (lf 16443547829))) (node (node (lf 1253527) (lf 17046757502) (lf 1253527) (lf 1253527)) (node (lf 3825639465) (lf 7896125300132025040954) (lf 3825639465) (lf 3825639465)) (node (lf 1576329145188302934) (lf 1022418281623388198) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 9445881521099734106302) (lf 1153025968278323222) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 104464343318670) (lf 981886979388424220) (lf 104464343318670) (lf 104464343318670)) (node (lf 97926681079912863791333380) (lf 9298239989218691383372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789388489) (lf 1022435875957178438) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260709) (lf 1153030366995988512) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187973) (lf 3391835) (lf 140750240579646) (lf 1187973)) (node (lf 11611234443) (lf 8486484153190006341676) (lf 11611234443) (lf 11611234443)) (node (lf 1062962225558880396) (lf 1022398488668962828) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303419347177) (lf 1153049057351761932) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5436219409) (lf 1089543) (lf 5436219409) (lf 5436219409)) (node (lf 1466515) (lf 139652607492186) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151126) (lf 124804636852246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986815033) (lf 7010591491709087449108) (lf 7986815033) (lf 7986815033))) (node (node (lf 5972959257) (lf 1135019265209892940) (lf 5972959257) (lf 5972959257)) (node (lf 103916399583387) (lf 1026922976333430842) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892579) (lf 1022421580829409328) (lf 1892579) (lf 1892579)) (node (lf 3416479) (lf 1153018271965249562) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 1144027563506122780) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 8855419053356566134862) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811051) (lf 1130531064315183192) (lf 811051) (lf 811051)) (node (lf 3162419) (lf 8560118002699601379364) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 103365904826416) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 1135033558256893980) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286981) (lf 1144034160575987796) (lf 5973286981) (lf 5973286981)) (node (lf 8389533805) (lf 8559955859918876213260) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403029131) (lf 3424615) (lf 882809986878046270) (lf 10403029131)) (node (lf 103915460059277) (lf 112162668904506) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071970524325265550) (lf 1022405085873045518) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023669) (lf 990893082621181966) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 13691297868) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 927840484922605620) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691760790363645214744) (lf 1022413883174158368) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 208915598884972) (lf 120956211822612) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 12550627475) (lf 1080983764853276679) (lf 12550627475) (lf 12550627475)) (node (lf 17114325179) (lf 7896134317226884448332) (lf 17114325179) (lf 17114325179)) (node (lf 57731273252903) (lf 1044959920468590648) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326223) (lf 846773497706709024) (lf 3326223) (lf 3326223)))) (node (node (node (lf 106501) (lf 3375437) (lf 1044931877553176624) (lf 106501)) (node (lf 3288670247) (lf 7600869300864496861228) (lf 3288670247) (lf 3288670247)) (node (lf 6107521091) (lf 9298185951520720978006) (lf 6107521091) (lf 6107521091)) (node (lf 16980484301) (lf 6493992581253686394892) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000834017453136398098436) (lf 3424627) (lf 1044956072983199812) (lf 81000834017453136398098436)) (node (lf 1450033) (lf 131955086458956) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1022413882368851988) (lf 6107603027) (lf 6107603027)) (node (lf 1024117) (lf 140747018584078) (lf 1024117) (lf 1024117))) (node (node (lf 83572884127876) (lf 15301640197) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819259559) (lf 8412697181293080428596) (lf 12819259559) (lf 12819259559)) (node (lf 9224362949183415074970) (lf 1022418281489170468) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445872513899808129212) (lf 1153012774138593302) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10805797007) (lf 15435874332) (lf 10805797007) (lf 10805797007)) (node (lf 14161584323) (lf 9371909871923351961676) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498665) (lf 124807321206846) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440925) (lf 120958896832544) (lf 3440925) (lf 3440925)))) (node (node (node (lf 335877) (lf 3490133) (lf 8560145035292481929272) (lf 335877)) (node (lf 12416589993) (lf 8855364991469339918380) (lf 12416589993) (lf 12416589993)) (node (lf 12248998395249496195084) (lf 9372026973210245202010) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1144046262788341966) (lf 990896381021896716) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 13892706443) (lf 3416479) (lf 17180639312) (lf 13892706443)) (node (lf 3959857203) (lf 16912449620) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623812) (lf 1022407285433204758) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974951) (lf 1153009475469443092) (lf 974951) (lf 974951))) (node (node (lf 14429642899) (lf 1144013270325116980) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 9298077849736501100602) (lf 12416622745) (lf 12416622745)) (node (lf 17248788641) (lf 1022425978204897318) (lf 17248788641) (lf 17248788641)) (node (lf 141304359002353) (lf 140747555340310) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 2214830105) (lf 963882476215304220) (lf 2214830105) (lf 2214830105)) (node (lf 125907840344261) (lf 981897974504915022) (lf 125907840344261) (lf 125907840344261)) (node (lf 1049465172316979368) (lf 140752723689542) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3227943) (lf 120957017243680) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253521) (lf 3539291) (lf 140750643232836) (lf 1253521)) (node (lf 1417261) (lf 8855464070661142249516) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1022413881831981068) (lf 1695823) (lf 1695823)) (node (lf 9445818464107210014896) (lf 6124994650483552600078) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10805715085) (lf 1105948) (lf 10805715085) (lf 10805715085)) (node (lf 31339638579237) (lf 139653278580836) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748119) (lf 1022405086678351898) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693418338862825528) (lf 103364025778196) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 12416393367) (lf 1135020364855738446) (lf 12416393367) (lf 12416393367)) (node (lf 9224218816401005428890) (lf 8043744288718243676218) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139018789) (lf 1130522265537675312) (lf 57731139018789) (lf 57731139018789)) (node (lf 3383707) (lf 103364428431386) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 126450682986524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 8855464089352839921742) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941731) (lf 17181728988) (lf 1941731) (lf 1941731)) (node (lf 3309875) (lf 1153049058962374692) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1044938479454978096) (lf 1597573)) (node (lf 8412526040113556504708) (lf 98967589650476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047159881) (lf 1144039658134208596) (lf 7047159881) (lf 7047159881)) (node (lf 7315693645) (lf 7231799293808627335180) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476787339) (lf 3391851) (lf 1044956072580546622) (lf 11476787339)) (node (lf 103915728511117) (lf 119859250413626) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434573) (lf 124804099866638) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007219) (lf 140750105985038) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 688133) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 8855364995867386429492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 1022424878290599968) (lf 1794139) (lf 1794139)) (node (lf 141304224719069) (lf 1044956069761974292) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698373275) (lf 1144040757645852679) (lf 14698373275) (lf 14698373275)) (node (lf 4228259873) (lf 8855365009061525962828) (lf 4228259873) (lf 4228259873)) (node (lf 131407277777095) (lf 15235252304) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227925) (lf 8560081971703559094304) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1155205) (lf 3457359) (lf 1153040263674527792) (lf 1155205)) (node (lf 3825541157) (lf 837764094328520748) (lf 3825541157) (lf 3825541157)) (node (lf 14698520779) (lf 9371981935014948159574) (lf 14698520779) (lf 14698520779)) (node (lf 7584211047) (lf 990888684440387596) (lf 7584211047) (lf 7584211047))) (node (node (lf 112711552868493) (lf 3252619) (lf 120959567265862) (lf 112711552868493)) (node (lf 7583703081) (lf 117661569302606) (lf 7583703081) (lf 7583703081)) (node (lf 6107586579) (lf 1022424877485293588) (lf 6107586579) (lf 6107586579)) (node (lf 8389566565) (lf 846759203250028564) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 15436128358) (lf 1237015) (lf 1237015)) (node (lf 855785096216887446) (lf 9371972909123995729972) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 139103053766861) (lf 1022435873675477028) (lf 139103053766861) (lf 139103053766861)) (node (lf 14093884496544902529118) (lf 990893083158052886) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12819112079) (lf 927840484519739420) (lf 12819112079) (lf 12819112079)) (node (lf 8338874188302428700867) (lf 9371927886321861476428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047258185) (lf 1130522266879852612) (lf 7047258185) (lf 7047258185)) (node (lf 3211553) (lf 855771895499833376) (lf 3211553) (lf 3211553)))) (node (node (node (lf 335897) (lf 3473751) (lf 1153029269094957112) (lf 335897)) (node (lf 3020251171) (lf 1026915279752036396) (lf 3020251171) (lf 3020251171)) (node (lf 12249124497688531337228) (lf 9298240002412830916708) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129454063665) (lf 1153030365653811212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731791) (lf 3539325) (lf 127558113624158) (lf 2214731791)) (node (lf 3959840787) (lf 126458199326806) (lf 3959840787) (lf 3959840787)) (node (lf 12544308436063486509076) (lf 1022424877619511318) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986798679) (lf 990882087907393556) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677910037) (lf 927843783054671879) (lf 1677910037) (lf 1677910037)) (node (lf 34638576050203) (lf 8043708259921224646714) (lf 34638576050203) (lf 34638576050203)) (node (lf 140752254075040) (lf 138003474595878) (lf 140752254075040) (lf 140752254075040)) (node (lf 141304291885296) (lf 140747555454998) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1319057) (lf 1144026463994478620) (lf 1319057) (lf 1319057)) (node (lf 1026932878448541828) (lf 1144027563506171982) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 893027) (lf 15234482256) (lf 893027) (lf 893027)) (node (lf 3244331) (lf 1153049058693939232) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1646745) (lf 3293535) (lf 118759872987216) (lf 1646745)) (node (lf 26941055082509) (lf 9372026947921477763116) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523106831) (lf 1022424876948422668) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153054011597586608) (lf 846761401870663694) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1204243) (lf 11543814188) (lf 1204243) (lf 1204243)) (node (lf 11363716797751741530148) (lf 138554572243056) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 118211661586583) (lf 124807187480602) (lf 118211661586583) (lf 118211661586583)) (node (lf 1024123) (lf 1044938477575929876) (lf 1024123) (lf 1024123))) (node (node (lf 14563877013) (lf 117653516222469) (lf 14563877013) (lf 14563877013)) (node (lf 139100906021037) (lf 9371909862027747311674) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076771388835266596) (lf 1044959919931719728) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260681) (lf 140750106083354) (lf 3260681) (lf 3260681))) (node (node (lf 55528894341157) (lf 981902372551442460) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023109831) (lf 9371981930616901648462) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958115) (lf 140753058463843) (lf 1958115) (lf 1958115)) (node (lf 3473717) (lf 990893084231794726) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 155655) (lf 3440955) (lf 7969822198936891752496) (lf 155655)) (node (lf 125905424130211) (lf 1144031961552699420) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466157489704943750) (lf 1035945568885194836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859755) (lf 639588118269378572) (lf 1859755) (lf 1859755))) (node (node (lf 1812045835) (lf 3391845) (lf 140751985410136) (lf 1812045835)) (node (lf 11068532857727317475340) (lf 117659824472116) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100949364581849158054887438) (lf 124803965763596) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974947) (lf 1153009475066789902) (lf 974947) (lf 974947))) (node (node (lf 82814444134824463330082835) (lf 1135001673158066220) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103916265447573) (lf 7896044232040197341236) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 124809334964250) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089211) (lf 855765299369590804) (lf 2089211) (lf 2089211))) (node (node (lf 32437539397651) (lf 1035945571099918422) (lf 32437539397651) (lf 32437539397651)) (node (lf 138551150198956) (lf 8855464078357723643962) (lf 138551150198956) (lf 138551150198956)) (node (lf 134705543946405) (lf 1022421581366280248) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244301) (lf 120956614590490) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3293509) (lf 990899681972748336) (lf 1335435)) (node (lf 1324114368224616454) (lf 117659287601196) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 15638012101) (lf 1144046255204073556) (lf 15638012101) (lf 15638012101)) (node (lf 16175177957) (lf 1153006176397639692) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155085) (lf 3408241) (lf 120959433048132) (lf 1155085)) (node (lf 130304812884109) (lf 139650460008506) (lf 130304812884109) (lf 130304812884109)) (node (lf 12396576851988690042896) (lf 1044959917650018318) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056419) (lf 1153030365788028942) (lf 2056419) (lf 2056419))) (node (node (lf 46732801187861) (lf 14362386518) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416606359) (lf 1080962874132299828) (lf 12416606359) (lf 12416606359)) (node (lf 12765696388194831515674) (lf 138003474546720) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 139104664527069) (lf 990876590483390486) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15944730714125) (lf 12482723868) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926021586976) (lf 1026932871938080844) (lf 175926021586976) (lf 175926021586976)) (node (lf 131407143297191) (lf 16846127292) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227927) (lf 990893083829141536) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3260753) (lf 140749300285488) (lf 188423)) (node (lf 11342766245) (lf 918828887621337132) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 8855464095949909688410) (lf 14698504387) (lf 14698504387)) (node (lf 8523735119) (lf 855787292689154060) (lf 8523735119) (lf 8523735119))) (node (node (lf 918828891648401540) (lf 3473785) (lf 140750776680518) (lf 918828891648401540)) (node (lf 97318323159184) (lf 138552290541646) (lf 97318323159184) (lf 97318323159184)) (node (lf 14698569875) (lf 124809334915092) (lf 14698569875) (lf 14698569875)) (node (lf 7852433461) (lf 990876590349172756) (lf 7852433461) (lf 7852433461))) (node (node (lf 1252047976952643590) (lf 17046683653) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1107989973884518550) (lf 9372080995515052818484) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 69825364451407) (lf 140752723410980) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304358953151) (lf 103364160110614) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 855771900466610318) (lf 1144013269854748700) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 55531042054213) (lf 8855473095452583051340) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608659625) (lf 140752723673156) (lf 128108608659625) (lf 128108608659625)) (node (lf 3178789) (lf 8560172043696106668064) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253511) (lf 3277145) (lf 140752253812792) (lf 1253511)) (node (lf 10994520700901422022666) (lf 8043744281021662281772) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130306960629901) (lf 9372081023002843512934) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312604388730732592) (lf 1044956069225103372) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5435957261) (lf 3473791) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 126458467762266) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 1022435872735952918) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023655) (lf 8560081965106489327636) (lf 2023655) (lf 2023655))) (node (node (lf 3825410069) (lf 1026932871938015239) (lf 3825410069) (lf 3825410069)) (node (lf 11585104749883086422042) (lf 9371873833230728282170) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 811075) (lf 124807187660848) (lf 811075) (lf 811075)) (node (lf 3260675) (lf 846767999745835034) (lf 3260675) (lf 3260675))) (node (node (lf 3422871587) (lf 1035941170838618140) (lf 3422871587) (lf 3422871587)) (node (lf 56630687948871) (lf 9298122896727891165262) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 124809335472216) (lf 909387) (lf 909387)) (node (lf 3506477) (lf 990888686051000356) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548875) (lf 3244351) (lf 855787295105073200) (lf 548875)) (node (lf 99517413531813) (lf 1080989262411497500) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973286983) (lf 1026940568519524436) (lf 5973286983) (lf 5973286983)) (node (lf 9224444023323630321834) (lf 846758103201513484) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2885902347) (lf 3539301) (lf 17181409374) (lf 2885902347)) (node (lf 97318390292621) (lf 131953475846196) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405532684431) (lf 1022398488803180558) (lf 131405532684431) (lf 131405532684431)) (node (lf 811059) (lf 792711605111881742) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 12080701492) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 7896125296833490157620) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 140752723329050) (lf 5973401685) (lf 5973401685)) (node (lf 1711436586065756268) (lf 8560172037099036901396) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 50031738724379) (lf 1144031961552699397) (lf 50031738724379) (lf 50031738724379)) (node (lf 174830805049402) (lf 9372026955618059157562) (lf 174830805049402) (lf 174830805049402)) (node (lf 9003056068993060733092) (lf 1022435875017654328) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211535) (lf 990883188224344096) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3227975) (lf 8560181059691454447664) (lf 1597603)) (node (lf 1035920284480454790) (lf 131952938975276) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302231115) (lf 9298140915524447191126) (lf 5302231115) (lf 5302231115)) (node (lf 16980484325) (lf 720652911562194956) (lf 16980484325) (lf 16980484325))) (node (node (lf 80999653353768227677749252) (lf 3506545) (lf 8560262135479863541828) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 119860458373196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716465226405969936) (lf 1022401787740766228) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1728691) (lf 1153040261392826382) (lf 1728691) (lf 1728691))) (node (node (lf 83418980840616371656237060) (lf 14630821978) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416508055) (lf 8486466143189543338036) (lf 12416508055) (lf 12416508055)) (node (lf 1126020867820241098) (lf 140754333990944) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9445872513900345131228) (lf 1153009475603660822) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1279038238836817932) (lf 14362001436) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033746499) (lf 1144026463994544204) (lf 5033746499) (lf 5033746499)) (node (lf 1908841) (lf 17181925564) (lf 1908841) (lf 1908841)) (node (lf 3162395) (lf 882808891795603488) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1237127) (lf 3391829) (lf 1044938479991849016) (lf 1237127)) (node (lf 11879653541) (lf 927836086876094508) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921869) (lf 9298194960918998990938) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718439) (lf 103363489021964) (lf 17114718439) (lf 17114718439))) (node (node (lf 1216014781417381894) (lf 3219847) (lf 14764720208) (lf 1216014781417381894)) (node (lf 131953274978448) (lf 15301640276) (lf 131953274978448) (lf 131953274978448)) (node (lf 46734814781461) (lf 140752723279892) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554908639412) (lf 846764700808249364) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14429659287) (lf 98961684070407) (lf 14429659287) (lf 14429659287)) (node (lf 466985) (lf 8043699252721969889338) (lf 466985) (lf 466985)) (node (lf 1576329145188270158) (lf 124807187578918) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 1153061709118619838) (lf 990899680227917846) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 104464343285902) (lf 1144016568389681180) (lf 104464343285902) (lf 104464343285902)) (node (lf 97926681115941660810297348) (lf 9372026965513663807564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789388457) (lf 124809335324742) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309861) (lf 120957017128992) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253509) (lf 3440987) (lf 972885284268736580) (lf 1253509)) (node (lf 12550758563) (lf 8855419034664868462636) (lf 12550758563) (lf 12550758563)) (node (lf 1062970472097464460) (lf 1022405085738827788) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 141303419347121) (lf 846758103335731214) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9731956877) (lf 229381) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 126459138850916) (lf 12550824099) (lf 12550824099)) (node (lf 103367511405016791359471638) (lf 1044959918186889238) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986683961) (lf 990893083023835156) (lf 7986683961) (lf 7986683961))) (node (node (lf 5973155865) (lf 1135019265344110668) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150620029098) (lf 1080966172667183162) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859779) (lf 1022424879364341808) (lf 1859779) (lf 1859779)) (node (lf 3449251) (lf 846777895350632474) (lf 3449251) (lf 3449251))) (node (node (lf 11476967587) (lf 117653516222492) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 9298140911126400680014) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 614443) (lf 140752723837016) (lf 614443) (lf 614443)) (node (lf 3195187) (lf 140750106165284) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 972880885416919088) (lf 1138821)) (node (lf 6641602578041397330052) (lf 1144040757645852700) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028805) (lf 1035953265466703956) (lf 7047028805) (lf 7047028805)) (node (lf 7584194637) (lf 1153002877862707212) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476770955) (lf 3457383) (lf 1153029269497610302) (lf 11476770955)) (node (lf 103915728511141) (lf 113262180548666) (lf 103915728511141) (lf 103915728511141)) (node (lf 130855776895118) (lf 1022408384407977998) (lf 130855776895118) (lf 130855776895118)) (node (lf 2056437) (lf 1153022669206519822) (lf 2056437) (lf 2056437))) (node (node (lf 12013756563) (lf 13691314252) (lf 12013756563) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 7896134304032744914996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384969) (lf 1022418281220735008) (lf 14564384969) (lf 14564384969)) (node (lf 1711436586065756268) (lf 140747421122580) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14698111123) (lf 1080989262411497479) (lf 14698111123) (lf 14698111123)) (node (lf 2089151) (lf 8043708269816829296716) (lf 2089151) (lf 2089151)) (node (lf 108203214782563847118798918) (lf 140752723574840) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424531) (lf 792721500716531744) (lf 3424531) (lf 3424531)))) (node (node (node (lf 172037) (lf 3440973) (lf 140749300170800) (lf 172037)) (node (lf 3825541159) (lf 8043591158634331406380) (lf 3825541159) (lf 3825541159)) (node (lf 6107521035) (lf 9371972927815693402198) (lf 6107521035) (lf 6107521035)) (node (lf 16980484269) (lf 7231862344203410636812) (lf 16980484269) (lf 16980484269))) (node (node (lf 95117487743115) (lf 3473779) (lf 140752253911108) (lf 95117487743115)) (node (lf 3288703017) (lf 138552156323916) (lf 3288703017) (lf 3288703017)) (node (lf 5704933395) (lf 1022418280415428628) (lf 5704933395) (lf 5704933395)) (node (lf 958565) (lf 1153049057485979662) (lf 958565) (lf 958565))) (node (node (lf 810731505810817156) (lf 15301910628) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12013854871) (lf 8855419039062914973748) (lf 12013854871) (lf 12013854871)) (node (lf 1126020317460381850) (lf 124807187562532) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9335178535360133824700) (lf 846773497035620374) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12819112091) (lf 16107044892) (lf 12819112091) (lf 12819112091)) (node (lf 13624729795) (lf 8412697194487219961932) (lf 13624729795) (lf 13624729795)) (node (lf 7584161895) (lf 1022425980218163268) (lf 7584161895) (lf 7584161895)) (node (lf 3490077) (lf 103364831199264) (lf 3490077) (lf 3490077)))) (node (node (node (lf 204817) (lf 3539285) (lf 1153025970560024632) (lf 204817)) (node (lf 15637815465) (lf 9371873825534146887724) (lf 15637815465) (lf 15637815465)) (node (lf 100344827885064449117683724) (lf 9372081016405773746266) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1974385) (lf 1153025967607234572) (lf 1974385) (lf 1974385))) (node (node (lf 927820697673220230) (lf 3441021) (lf 120960775340120) (lf 927820697673220230)) (node (lf 3557187619) (lf 17046683732) (lf 3557187619) (lf 3557187619)) (node (lf 12544308436063486623764) (lf 1022408384944848918) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974935) (lf 6493992585651732906004) (lf 974935) (lf 974935))) (node (node (lf 14429642899) (lf 1144013270459334708) (lf 14429642899) (lf 14429642899)) (node (lf 101716906541208) (lf 9371864826031473524794) (lf 101716906541208) (lf 101716906541208)) (node (lf 17248755873) (lf 1022435873809694758) (lf 17248755873) (lf 17248755873)) (node (lf 17249067261) (lf 120956346155030) (lf 17249067261) (lf 17249067261))) (node (node (lf 2214830097) (lf 981896874993221660) (lf 2214830097) (lf 2214830097)) (node (lf 918844288368394372) (lf 1026933971449708622) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1080992019110232232) (lf 124809065988176) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3260711) (lf 1044956070567280672) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384593) (lf 3162463) (lf 972886383780364358) (lf 1384593)) (node (lf 26941055131685) (lf 9371972904725949218860) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523139655) (lf 1022418279878557708) (lf 44535523139655) (lf 44535523139655)) (node (lf 1085498367919587504) (lf 846759202847375374) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879456909) (lf 139646903238684) (lf 11879456909) (lf 11879456909)) (node (lf 31339638579221) (lf 131956831289446) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415303) (lf 1022407285701640218) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338862694456) (lf 972880883537870868) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 14563877015) (lf 1144027563506122757) (lf 14563877015) (lf 14563877015)) (node (lf 9224227823600260169882) (lf 8412679170193105797178) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280644) (lf 124809335144496) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178761) (lf 972880883940524058) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 131948912214044) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 9371972923417646891086) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056429) (lf 17181925596) (lf 2056429) (lf 2056429)) (node (lf 3375413) (lf 6789194543922755797030) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 140750106263600) (lf 1138823)) (node (lf 8412526040113757855876) (lf 102266124582956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512069) (lf 1080990361923141716) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 990874390789013516) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624270987) (lf 3457387) (lf 140750239809598) (lf 13624270987)) (node (lf 130304812916909) (lf 125356808634426) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535523155985) (lf 1022435872199081998) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056439) (lf 1153025967741452302) (lf 2056439) (lf 2056439))) (node (node (lf 46731190509587) (lf 1089620) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857884217955877012) (lf 9371873829932193398836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232909840411) (lf 1022425977802244128) (lf 52232909840411) (lf 52232909840411)) (node (lf 141304224719037) (lf 140752253517844) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 120409073868939) (lf 1144046255808168048) (lf 120409073868939) (lf 120409073868939)) (node (lf 3825606689) (lf 9298086866831360507980) (lf 3825606689) (lf 3825606689)) (node (lf 131407277777063) (lf 16845865040) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277077) (lf 1153018272367902752) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1220741) (lf 3490127) (lf 120958090985520) (lf 1220741)) (node (lf 7046766629) (lf 8043618180232095678508) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 9298239994716249522262) (lf 13758980235) (lf 13758980235)) (node (lf 8523751535) (lf 1153018271025725452) (lf 8523751535) (lf 8523751535))) (node (node (lf 774698310208405636) (lf 3375481) (lf 140750776565830) (lf 774698310208405636)) (node (lf 7583703057) (lf 119860592590926) (lf 7583703057) (lf 7583703057)) (node (lf 14698602707) (lf 1022425976996937748) (lf 14698602707) (lf 14698602707)) (node (lf 8389566549) (lf 7969669061156398088212) (lf 8389566549) (lf 8389566549))) (node (node (lf 47830433718291) (lf 16107217008) (lf 47830433718291) (lf 47830433718291)) (node (lf 1107989974287270054) (lf 9298194940028278063156) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16980353229) (lf 1130522264732368932) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529086) (lf 1153022669743390742) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403111055) (lf 98961684070428) (lf 10403111055) (lf 10403111055)) (node (lf 1613893) (lf 8486529206778466173004) (lf 1613893) (lf 1613893)) (node (lf 7047258153) (lf 124809335308356) (lf 7047258153) (lf 7047258153)) (node (lf 3244321) (lf 990896382364074016) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598041) (lf 3490135) (lf 120958627741752) (lf 598041)) (node (lf 3959791659) (lf 1035922479140995116) (lf 3959791659) (lf 3959791659)) (node (lf 112713566560397) (lf 9372026978707803340900) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510992464) (lf 120955674951692) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288473615) (lf 3359103) (lf 17181671518) (lf 3288473615)) (node (lf 11289668610479358230546) (lf 131955757547606) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1761367) (lf 1130511268676403222) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 1153011674492731412) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797335) (lf 927843786880041018) (lf 2214797335) (lf 2214797335)) (node (lf 32439015923739) (lf 8412643141396086767674) (lf 32439015923739) (lf 32439015923739)) (node (lf 17181671584) (lf 1044959919260631078) (lf 17181671584) (lf 17181671584)) (node (lf 3162371) (lf 1153049058022850582) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 113255335444508) (lf 1335331) (lf 1335331)) (node (lf 1026932878649892996) (lf 8043744299713359953998) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 893003) (lf 16845094992) (lf 893003) (lf 893003)) (node (lf 3375405) (lf 8560036937906308562980) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646761) (lf 3318163) (lf 14765490256) (lf 1646761)) (node (lf 59926403915789) (lf 102266661453876) (lf 59926403915789) (lf 59926403915789)) (node (lf 61029271347279) (lf 1022425976460066828) (lf 61029271347279) (lf 61029271347279)) (node (lf 974965) (lf 990876589946519566) (lf 974965) (lf 974965))) (node (node (lf 1543675923) (lf 11543830572) (lf 1543675923) (lf 1543675923)) (node (lf 11363716797751741530132) (lf 139654083887216) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804116066455) (lf 1022424877887946778) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 140750106034196) (lf 1040507) (lf 1040507))) (node (node (lf 12416458905) (lf 117653516222471) (lf 12416458905) (lf 12416458905)) (node (lf 139100905971885) (lf 8412697184591615311930) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307766132901) (lf 140749300326448) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293449) (lf 1153025968546758682) (lf 3293449) (lf 3293449))) (node (node (lf 88253503491431971867082756) (lf 1026938369496236060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7896134315035445444742) (lf 9298239990318203011150) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056431) (lf 140753059471464) (lf 2056431) (lf 2056431)) (node (lf 3506485) (lf 8560118003799113007142) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p41587 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x60492bc0f90101495602780510685494e42684d6a4a31f243bc477d80c61df4433524da49a1dea927c865249b22f442247cb917a1f2a925d0ed074549260c1808090e71b6c2a284b90a4621cc441880b11d20d942f48744a48f151c5f35245853a0e1a921c25f06c949060b0816f09d944f687786bf227948fe25f83b907fd48f63118714901b203440e8874a4771c1c36f864f0e9948e612f826303fd44a61c6912906c5216e462885aa46f220c41f51d58c7e151436d91d4a2771c0c0c7913aa46b20744064897915a225a46fc8df10061cfe37f873f0d160d82919c6ff071a1cfa918d12f11a148be2fb85f3072e4392916c07f05a148ae38587310d3a0dba8c8c565232148a636c86430e79489e30286ab0a69489633b82b5074d488e1f38596a2571dd489552218ba6487e12a8356a43b02b41e4845aa43710e42345219884e02023d7c8cd0f5d485e3be8062a42b094c2eb5213897213b2908c5a50ba9483e3158672a41b18fc39e489f913e17c2905c64b0e95482629d87330d3614ba903c6e10e95471e38586af05de0bc48e38536a40b13140185203833a234e38585310d5e0dda3b6c76d11a5480624e8664a3ff0ba48cb51b5830a47e28d7c26b235d21ae470886aa2571c0429285230bce46d20cfc70b033e112489591fe8e871bfc3a151ff8e1609c40cf8374a3fb191c3a1513f8c961d42436c64d22a11dd637e88df11c61dd43b688d110da44fa8fdc271033246c61c891b0a35f1c2c1ca91aea3f31c2c174839106e147de30191f0a3eb05640e551db8e16476a8f9c0d3058d0b3612b82c685930b3403b82c8a3e31c2c1c990e4a3df1c2c1c98752a3db1c2c0ce90f6a3d71ba40ac8346a3d31ba41a3450982b2140e28486a30a05479e326860ea3cb111422080308e1f1bfc387919523c71bfc36c86430e7d166e2b2859aa3c315b432883fd0dca16b28efc4392345477631087198d7e1c628edc19d21cd1d563aa874ca3b30934123858aa3af15b42b8822ea3ab43d439e489b8eea226c2f851d39076220c3f351d18c5a3f1c11747718ee221ca8e7c621239b151c37f91cb0e1e23443ba886b11be206a8e5c5470866191c37f867f0d061cf48968520a393235443651c7888e00c28e2c26b23171c2c174918aa38710fc21d8030a3831cf4896d12d10d946fe05183bb023200c28dec37d0c6e0aaa8ddc0a7055946e615d8660a36f225447251b58d121cf28d9c56f0ae200c28d8c70b235f0ba41bb51ad8db6152439e4839915a20e28d5c53f0c6a1cd28d4c619093a10bc0568458a34f19848d2c8d311aa229a3b0c7610f1a03328d1c63922a1468631f919f8dfe1cfa8cec56b0d9218bc2c5519b9f823c240d48e56a33315ac3199150a32f1ba40ac8340a32b45ec46f51938d5e142a44ac8c51129227644e85f0a3230f9c2cd485d912e22b442e518f8562463607b82cea3170e441b751878bfa17cc8c35189897e1ba40ac850a8e7b1bfc39e51878d92162a8c2c52108b246068c0886aa307237c8c0c8e1106945fe0c18356a2fb21ac8bdc8e111a11df6451877ca2f30bb43588115068145de1d88400a2eb01442cf822e8643010412381ed04350c5e18b869d064102fe01e829d017d45ce3cd9171919e1ef28b7c4bf0a6145b6087810d0d61015602c8055010e02ba8b5c2e306dd45a61708340a2cf1a943578500a2cb00fc0bd8080a2c715b42d3860ea2c307b410c82170d9a0c6a8afc1ed0431457618d83170d9a094c2ea515b80a60edc21c83fea2b30144134822e9fa315ac2b783d89f8f092412382aa9f873f0c7e384131fa1455e68f840d1a4145560f982729f87106c20b8fc2a2a7107c23451518e1609ac307514f8ca210e4307514d801e000426883caa297014412580808267042c0995149821605ec099514780a6108c0404fdd9fba19747e95145a286030431c82aaa28700f405f47c9919e1f228a0c00f000a000403183e90eee20ae466882a8e2f1dd44688716a27f148c2928683227b177c38b513b86ce1a44293513984d60ac41558375012a03dc060513783fa1dba89ac7050c5e1b2439845dd8bba1c5c4688775100622c41b085ed0d2517762ee85e10d260d84899c8b5118a201a888c109027120de38491108edf0f2436180ad0ac615f4444876f0fc620dc88385ef08b544c60cb819b006144be4708802a25b1db4471512b8d5e14da873d0e70a6d44a6345873ea24f0fdc0185125870e41b2883c625220d440e2b186c50c3e440a891c1590a094486171831e8b1315ac2c4511f8f4e22f43c8511d8dd21ac288dc1f7056a0a0a40dc6ff0c8e10cc39e86890a411dce3b9881aa2330ba435851178e2a17841b0511587a600c2889c709097e4446221852ea1f31c2487c510f8d82188c38851098e160ba41b748058dfe44243ba88d1220220143b688e30e821d0c33f85db0e2144061b1868522014436471910b91aa2012884c6ff1006237c1b1868b0e81441e0568286a20b158c881c1fd0af944061b285e10e2143fe21385d6a1fb1bfc435886d0eea1db446888e30e1e176c39e50fb8f1a233442050f9888643de25f8536a1eb17c4471889d91aa2272879c6b50c421c42878c6bb06961bda877c701096a1482876c81521d7238446f50e98ee223a2873c4c5098e00c2872c6e30ea5174e03a807b05a117462e8807f0ba5) (ReplayFast.packedGroup 6 0x165e2b28596840300e410042038072080a0ffc03903fd0f3601d83cc879700ec1e543cf80760f3a059c035016502be01a80ae816300d405840b5806a02d20a1c0470285051e0238146828b011c0a24141808e0502096c0370259032e02280ca819b011406640cf808a033a112c0490449088e0248222825f00dc09743d180760f42102c0390409089e0248226825700dc09543eb80960faa1f6c04b07d90fa602583e887df012c1f747418dfe1d022ccc5650b311f8646a87e08f6723543d9484f91aa213a440c8d5110d1f7647087dc90b32384448484791c221623b3c8a30ecd209645188248faf228c3eb47cd91461f323c4c8a30f111e4e45187929063228c423482f914620c23cbc8bd0f2d1d9645e8764904722f441147d5917a1f523d3c8bd0f4d1e7645e879c903b22f44174801903a20023f4c81d0fd11ee640e87b890bf220c42f48559106215241dc88310751ede44187b690ff22b444f41eb915a07aa43bc8ad1155041e462810690d3231446147fb918a1fea428c8c510a1212e46288889027204c4404829902620a2419c81310d12086409884a9023204c41947c590fe1f123fac87f10211fae43f87ea8fb321fc3ec47cf90fe1f3a3c0c8cf0f011d8e46787628fe7233c41047b1919e1ec23edc8cd0fb5099e46682668ebf23343af47f1919a21da3e9c8cd0fa51a4e45d86928fdf22e434947ed916e1a4a3eec8b10d2517c645085f085bf1fcc16f47db8fda0b7a3e2c7f505bd1e5e3f882de8f031fbc16f42678fb6099a3bfc7dd04cd07ae3e281ea820f1e5c08340638f02018a3bcc77f00c51dde3bc80628ed71ddc03140158ed600523b3c76700291da63b480148ecb1d9400a47638ec6005296bc3c90c3a1b0c22d80a7056207dc2be51fd8dfe47f21b0c70306c10d8e381836286cf1c0c1b347158dfa1c52879c6fd21e51d1637f87448a4b1c0429245298e0214a2290c7010a41148e38085228a4f1c0429345798ac615e22bdc5630af515f62b1857ca26f189489b52bd80a64af295ac62d25694aa62b792a8a4ff15b493f52d58c564a4294cc62b253148fe029923ea27f1c1c89f520b8e0e482a903c707240d4b4e1249174817f03dc05f51d98ad647628bbc05322ed46f613591bca3571c148d551ad8c8e46b287bc70921ed45be384916ea2d71c2c8b5515f848e457a8a4c03f229104ce01f8132845f0144117440380a6100a203c053080d1006029840087ff014c1ff440580a610123a7c7070e9d1d36383874c8ea31c1c3a8474b8e0e1d2a3a9c7070ea5439638390e48433010410c45338e1214ca298c7090a610dde38583768a6f1c2429b452f8e1214ba29ac7090a691cce3828732818b00f406240c1807a03020fac57103e90ef62b783bc827300fc09c4135807e04d206bc04d01ad16b62b685aca22300fc88840c3807a030a063c03d018d04de01f8136827700fc09d458b8ad6162a2c7c56b0b1d16ae2b685aa8b5315b42d442178082085a10fc041043d086e020821a843b010410e43d980860f621ebc04307ad0f7602183dc87b7010c1ed43df80860f7a1b7c70b06dd0dc6385837086e71c2c1b943758e160dd2887c6fd221d16362b5858c8b2315ac2c847378e0a1cda39ac7050e691cc638287308e5f1c143974c578dfa315a913c709244d475e02891d69fa3010c7e8475f8ebe0052968c0ed081a49d2967c09f0c1d4b3603181290f361de2965d049207a1bc480652c995fa0aec51852c7880615bc1dc86b0a58b1ac408d92bea587181c138826f0d624b0626084c300614afe3038605014a46ca874cfbb20a20e7c80f483f8c861662244c6ff0c8e12243a290e9107d4af61db8400a577187c0fe8282a5730ba41c891ea98af1c0437f8c56a56f014c28152b5858a4a42959c6d90db630ea958c1bd0ac14abe7b681a51c7d4ab677881a31ee54aae3218af89e0b395478281a91f7d4aa62108425077938960d181a91c494a9e32692a58872125a951cf1b0352399238bc6fd0e2d4a86875888491bf1bf446f529f856a19f294ec6bd2537186c388c6fd0e211f9645687e4a53300f40218472a52f10cc8775295834e33d2949c64d093143b687683a48e271bf4389428d851a183a7b2ced51c66069c7b252918c9a19e28bdc4b90a8a148a46fc71122f6237a41ec8ad10793d861c689109c47151439e4803900638b40d38f609007068c0d48e228e2f1c5c401528f91ba1dcc1d1528d89e61ac2945c2d505f9222e17e888b115a1ff2944c387063d4a1e1c282b0a26744cc34952858466357a935c06324d602d2941c64d0ce54a060368071058d385601f803d008638542ba8e109db300fc020812707123b6293fc6490b5549f6174833ea4f722b44454761808a1d8293cc6430b2d1dee45e877b00c549de42581d910261f0a93ac4ad249b4934031525180c649440ff52738d7a186c2b1831d03ee15e438892719112231446b526f89f2073a936c8610f4723343d1525782fe495a459c8d511661a4a930c1d924c21e9a431c8630f37233c3cd526ba4ba1de28b8c0ff02851e168b88784a4d30e345805267809e01441a352658d8a22d646288b50d251fe646a87f890cb22f443252638f761e36466878ca4c322f43df5247a4c2491c61752618a8a15245f7485d8dba13ac42e8596a4bf210c92ec8cf0f09496e0ac8342a4b3)) (q (ReplayFast.packedGroup 6 0xec20983cd009208d498847d184ea18ac21c914508da113432684750cae1f443078dd91b7a35d4209867106520a646f68d591a7e129411c857503c208043e788488fa318ac21c914508da113423a86570ade15c42b58dd71b7635cc20184130ce20954194940b00fa37ac1ab8d571a7a0bcc11c81e103fe1f4441084a4a84710e432680ef092d179621c864d0bca125aa0cc07700ea0d5a2f2c62b0872164c92584df228a11b404b86070c16014c1f093fb0c9a0e2c1a480ef03860e5c9ff86770b5e09642119147282e100c01783b9065a0c8c1c8835511861ac435985e5280b12e42598c14a7ff0954a02524b872e0e2c1f0864d0c56492c33b85af282e10e42c9842304b2175424b856b00a64fec1a4832d0646506438286c927fe183c35892c30962034c8a38355284217962b286d50dea231c46088970b2e17944598aa705aa2a4aa10c6b90d762ca2a0fc18f137550662d7834928321ad436a86f525fe1c4aa0ec8130f59506e9608504a6531b04994541987160f8458094178db2478c8db88a2a82b1a94a03c6af0a09492e21c864d249603cc24b524b8ce218ac326839724960cb445686a903dd492e15a838b06922b8c92591e2a28b107c8a241ef84aa014c21c93fb07ee0fc404081750a0a1a6c35786ab03de501ca09c3db08d95046134860ea81f21a4472540d83c207faa05c2990431502601d924ca80f183c24b9405851e4ff20f7c0530ad6162c30786b103de125c04e92c0a8071c74364940187b611a29ffc70500a64b1c8a2871d08d14ff607982c6a7f7010c01e846ca7f315bc3558403092e071428253ef84d64fbc9e553f78e160ba488e53f582fa04ea9f9c26b06e54fc66138bcf168a317c89b8a7ca7df1a741ba53ed85e20dd29f5d1950e254fa607a80c6a7cf194411685aca7cb1e6c3d253e38ca2183a9f0c7fb05fd4f7e365837b05c61cc42fd8374a7bb049c17f53db8d6a1c4a9ecc6bf25d14f1e1748393278e1d329ebc61d27414f5616a8362a7a701d416753d18862116a9e7c6d30e814f36961836ea79718dc1be8730a793039c257925fa4be02ca3a6c6e307261d329e3c60306ed4f160fb8300a78718dc39853c180ea04d29dfc6510dca0ff42d453bd885217629ddc12714354ee60fe86c50af14ede35f8712a76b1b2c39853b386920d029d8d2f315e14ebe36a88b4a75b0bac11753ab8d9a1ac29d4c6d50ded4e9e1e9846ca74b186c3118a74a74712d429153a1879215f29cfc2e3258645aa9ced12d0a494e6e8f2860ea5db1b3497653998e2246543a05397909e238a9cad2c306e94e4e21c93918ca24d129c7c6cd0b114e362f58520a717024c0184873831e21ca9c4c6c10e214e1e10a8316a70b143c27653838a1e13529c0c62305054dfe10a858aa6fb1b942d5537b85c60dc23bac7750e814de63608712a6ef1f7446853758ef61e429b9c60d055d4dc625c84b518114dbe2d7858aa6db01e41ec536b87f200c29b4c2a50c1d4c3e259930ea6cf1e6c3bb5365842a4d8e3198590a6c318c41ed535f86f61cda9aec50d06921bda9adc4b309a94d66135836ea6af0b8c35842f790a221a445a84d705ee1bda926d24d09514d563b888e90e814d4e36986b526794d463b68710a69f09ac8b5534d812e450a9a5c4b52669475621e91d4a69314e42af53478f6e06b29a2c3fd09214d0e3589341876a0f5a99fc6df0c9e1d2a99ed0fd0a42177c2f3933b8e22465439e53358d7e233487e852111c64cd299cc81d10894cde8758521266b179c39e53338d8612cc26a8853109a49ec423857709d64cc62d783e10b514cbe2d7932d8a1a1bca995d1950e214ca609384db0e224c9e42a88daa64b0ec41ff53238e2248c69188362a64320e4429531f8d6e12e42879300a63b14fc970531b8c9e1b7c2109319885216a298bd1c90a414c561f08490a6270f2c988c82900c54c3e28784eaa61b18bc364872ea6171adc2bb5309916e4c1e379930590b222fa981c897116d4b8e31792e2a6030f248c252ff8eda230297ec6b70b661bd297dc2590bad4be616a85dca5ef21a443752f58972143c87784eb10b621ba979c5b325e318748b05185a30a44ea977c53f0abd4bb610a8318a5d7238c8e4913aa5d3188c38852e7879242da466d1c90eda2332972c1430f461daa971c6c90b114b8631a872ea5bf17e439752dd8872124296dc57725b31354968c855111949e63108710a4e745f438952398c4248e4935d17d0e21495e221853b0a5d490e9188364a47b194c90352398972488e2188520a4130f842cb51d58a7214ba10fc24f043d47462198520a30b13548bdc85110dd45c625f852ea2c30f242bb514d8ca61d2a249c601092541a683486f121b545161d88402a27b143c379513b886243ba89cc04b25a144a601a926aa2471bf49394ed985e63b6288bc7032251440637f91d4a1cf1c048c248e18e1644e22eec6fd0bb9235637e911690bb159442e48cf886244ea439c70310e5233637e913c918b01448e848c38e12439a45ec04122c122ee01e914491731bf488048b78dba488a458c70924111dbe312876e9037151c40d483f8aca20fa456c6e9224522ae02391709147159493c48a184aa495a44fc6ff22f5224601c923891131c0c92148878dfa48f23aac7070ea9220e20a914c86cb1c0c1b245778ac615da094c0370251) (q (ReplayFast.packedGroup 6 0x1582a58d34107ae0ec428054afa4f621c2a56c83b111952ae21383dea9531d6c98e54a78c7e0e3489354a587ce46b42a488e7107a1212a51c7070dc650da457c83b115d52861cb8752a93f0aec1d1549d84be0d82a4dc25f1341526635c89aca92f1b9c35854958c9e524e1cb90e4a9031b84a4094950dea16dca4954958dc21b54a49c9b5072e1faaa40c349069626941cb9480a90b521447348a785c6448418c817b0269220644088a6968f2d1c47254918b76523e2bc948b0de952362dd8576a9172204460548985660abc104826d0061521e2d88576a90b21dc33054838c2a1c529bfc63326fd52061709196a73f1c2c9cf414b805600940a5941aa8ff45b4a3953e388060ffc8ad93e2a8fb045408986b0903b03840588787103a11f41f4547ba8de1daaa3cc4d108e703fc096446b8be61804236446788e617e4235446188ce1184307527781d649dc253547785de09bc1ba547588160eb409587a1079551ce0bc8134904f105417d849903fe1f3c413547181d61efc0ec546f8f460502a36c03501ce1daaa35c5a109ee100aa33c0e3006a011c07f87770f36519aa34c5fb0c1a11ba441c8830161519e0d4812aa8cb04040d1812aa8c707ec1e754618aa219e2a2fc6cd0b21517640887ac893313441d683ca8927124c24c47eb8c9e1d4a160c7790fd60b02a2dc8290f154f4e03d93d2a8b305040088222a89f1b8ca27545788461012a2ac5f30c0211ba3d0c8290f41514e3e982228ec302343b05451821204d2a27c3970e9d513630a8cbaa89710443bd54498c2a4e22a23c6e30eae1d3a8c9c6e902b2464c8f554458bf2183415543458c6e1b2c39b433d868a1a9419e544384b24ef2a20c16901fe50fe2738142a87b16cc101543b822e02541b581a0a873045c358543785c21ac218ac253005645b418a94358b06086aa19c5850bb150c6094800b015d50be0858134a85b16141ed542b8dd21412a14c095018150963d188aaa8271e643e98224a813021406680b124ba1e3a988c12927ca050a97cc2ed00614a6e6e18790a49b16041ed473fa1d644bc39f5219902e205488590eb0e7d469e35686a10685449e3818da310fe2024473873e9b471a1c3478d9fa33e3546886836099cb110c29b4cdfa582506c2808155224d336e127821a9977469c3884c5784a20862597c15f1bbe040c3c88b2d8f4e050a3e8c0432431179620c80eb24e907be32686570c5610e4248849703de19dc2118b2d0bca0fe42e287d101a60f6c236809322851f4612c83290c16108c029843927f61f441aa8b2f228e03bc15747d18e161c14195844d08ea0e143e84b2f84b20d54182914701de0ab23e8c60b055e336c6d18d9f1aa235ac077804702c61064076823522ca493401b8cba8bcb193431581ef0cee2cb412c832b0d3e1aa4282860b0d2e10e4248842300a6125c2f2844d08ea195c2ea9145080611b42c8802901de450c8b282150fa20a8c66f8a01165e301c0938cba986b213c4604b2d8c9a18ac21c81ef0cee33943078b2d0722096c2d785e507160d243ad8af915421ad49888712968f21a437a4b2d8c9a10e424b862b19ca183c04e849103de19dc21182590b5e014c1f093fb07fa0fe42d085c5282603bc8a381c328120e441c583490eb21d6c19183550d9e1ac42588b2d0d6e30d45a386db0dea230445f876d21d64a6c3a08c498a8a2baa5a3cc570ac61b5c37a88c10eda22cc94d8b4705aa2e4261acae30da61bd4460876d25362b82596cc4916ee301461b8c35165a1b4c35c92f8989331246308b3d1716508416a86d70bb9312636d94250d72312437a942790be2322a12cc1b181e508e2a2935298931b6c35c850f0dea13ac46085450eda1c4c6245409918609a48a153ff831e06b29fcc5db233d4c4646b88d110d244bc37a88498d160d820f7c64d0872125c672862b0ce2212430793ff08da193421c849701e61244315832d249607bc8a248498c9a10e424b862b038a070c06a825527fa19c424885e5089a11d432b860b0d3e1aa4282924b228a1f4423680bf10922b72925c32d065249fa76dc10302813a0606f80dd1f2d37b60bd830706ad377e04680cc9bb303ac0708e809b871e9c0a044ab806e00ec01c8eda894b129402d84aa9aaf1b9c2d64ce5887219342b6856b19ca09642ea84230921339632b8475089a15b4326862b0cee0ca42f292a7037a071421c849127f601342b886a101aa506c8a293f90812355c12a93fd08da0a741cb81c3236603f46724d579bae355c6f58d2319ce36ec024823901d6057ca044ce588721aac29b856d089a11d432b8add0ada143c6728c23182215146ee4dbd883237826bac1e10449179621c864d0bca12426accdcd1aae16546f54d3f8f9e1de22f2c62b0872164c92584df228a11b432684970126508c2f2846900a64fec22684750cae450c3e88cdf0cee02fc195855503860cb4424860f23664fe407e840919ca342e67184e51bb9339625288450f4e33942728cd899cb34a4676816d028121264248419094a21143d38cdb09ca058c0a081031a15337e26f914504b2108c2ea832b080615cc2b583ab0c1e212420c84a5108a208c1e68dc309ca337a424cddf09ca33923e8c62b08724514236942327f6113432687d1056a19dc12c84230652451c2ea840302b615cc2b583ab0c1e37646de8d5901da) (ReplayFast.packedGroup 6 0x162c0fb86d329321c941bd89a506961f8440b88c107521bdc0e9949b8a1a156a3f0c4b105d223c447a91c90fc20a0c12d85ef06ee06140cc81190a5200c42a2822d257226ba94fc2790eb626dc8b389a10576186489f85b7136a16bc3ab89bb06be269c1d0863f0da6467c47388e311d621dc8e487730cca4a7c39b837b07460d2c4d2529f8eb626dc3ab89bb0a7e26b44d4913b093a15144d593bf135d459e13c875b136e44fc2db89b50eae26ec1af89a7074218fc369837d04d61cdc94f853f0aa2467c4d689a911c612d421891c90a42149c2a38545030a26ac4d7837507fa459a89fc2790eae26ec3ad89b706be269c1d0863f0da644fc8dc89a106fa09ac39b929f0a7e467c4d689a911c612d421891c9290346d4293529f871644228dcc619237144fe369949911e223d445488a510d243ac37a873d233e0d2c2a2838b134a26bc1bd86e9273d0e8631f86d3293217ec30886370c5e1c8c4d089b3057616ec33088a9114a212c8758579233e07f41c5916b13490d7e13c875b136e1d5c4dd863f0da60e348cf88e710ee0d7c30886370c5e26844d982bb0b7619821afc2790eae26ec369875b136e18fc1c6919f11c6442c8e488e510d2239c43b86ff29320e842d786f50696269489f90e30e6e14fc4d689a9096a185c293835f1b4621fa871d0e306fe526a89fc2790eb626dc3ab89bb0c7e177c218866113520aec29f89a106fe1cda1d0c2790eae26ec369875b136e18fc1c6919f11c6442c1d085ef086226a429f873706c20d9416a851f134a433c86e837f0cba4416164903e874309e43ab89bb0da61d6c4db863f071a467c471910b11ca21a43fd949907421cdc871825f13420dfc4d2834b05aa0bf437a81f70b764412871c38d294e0d8430c82d5134241a61bf89a4874309e43ab89bb0da61d6c4db863f071a467c47191c90dfe526429f89ad135212d430b8527294e0d7e2f6835f116509e613c89b70c520e842d7928313564c744d4872f0a7626c421889ad0e62438c4d3906906fe2684312825f227e4a7c4d985b3136a4cfc4dd8647224d4a7e21884b5293216242c583bf03ee4a7c429887109aa14842878547135e48f44dd513f87160e3489f89baa53f18943f2929f050541a62d79499134a0d2c16a93cb136616242c5906903ee215c40082fca79716bc2d988ef91de26d2871c6290e624f2c1bd90e313414d0e0fb81fd220b162c4d950e3935210c44d684b521c621bc29085270a8e06149e389baa1c726a431289a50b5e26b4a4c884b10a241a42c489b307924412834c9ad096a52641df84d50a1a143c4d7923d0dd226eca58854700fa01fc1ab906891e71714477c6490ce50e8698e89a904f226dc31489ad0e5e14ec4d883a1136610c425a88ef0a421dc447488f3135e48f44dd90e3245217144da48f3a63a26a413c89b70c521cbc29d89b1086226b425a8731074226cc477852110de216c3a694990a1e461427583bf07c216442c482530b8a26d41f389ab25224a4c14b93fc91df23bc4dd86e3241523be47888f50a8e15144d589af25224a0c12b85c50b9a26d441d808101e652cc0ee849309f20f840e7838b282d20ee0ed85190ac10e8621884b50e0226dc3a6949911e623bc2b1861d079215dc442888d111e21ac3ee883b10aa1dcc290852708a6116c26a84db020a039c20c80870a1a143c2898561135e074c91e89bb0a8e26ac2569291108a210415a879d0ef61ebc094834d03260e341d0523d8c96481a13cc74d263a26a4a4c861704f244d43988733136617cc2fc853b0b7626b44d883c9096a10c42bb8885111a216441d885508a6135424e850f135626bc248923d27220f844dd88a3136909e613c86370e5a268432b8dfd85920aec821474d8daa1d344da46638b7652641bd8663134a22a40fe884b0af109e632b931d13521c1439789ad0a7626c438084b5086209e46fe85bb0b6e26cc4da856b0b12162c3a683bf03ee52044d094b5134e0dec4d282c906960aec806825106ae1b9c174807d268552d64d085b7136a52ec4d484310e02185c12f94b4a96f1bc426a54b59342195c16482bb050635fc44d87dea90307dc30b949906fe4f2c14b89a5134e0d2c16a82fd0ffa1fdc41c87dd08a619746bf4dfd84f21cbc29d89b1135a12d438094991bfa52dc4da948113420dfc9e589a5134e0d2c16a94b50e9b1b4c3a6548184f209d4a4054b7a96e52064d0865705920aec82447ed90fe1fb213cd31d13521cbc29d89b1086226b425a85af04f221c44638521297226ec99f89b50daa5264379850f290226baa5cc8e7118e16bc4d684b50e025264369863f0a8e151437a89ab0de6467c4d783490a1a0e2ca5c89b50aca1fb41699196a9730ff428442798b5e4c744d4872f0a7626c421889ad096a1c04a4c8279136a52eca5c89a106fe4f2c4d289a706964cfc4dd86d3071a1bd4a5ed40f233d52e643b84310c2e198ca5c89a6a97718fc3a654b984be529c3a6d33f1375198e15d86610c7618fc3a689ba84f321dc41c85af0c2e164c2b2863d10fe198c22d94b7134209e433054b78daa1594a4c837f279626944d3834b05aa52d645988c10de9198e32b85d110ee1f942d789ad077e16440fb82530cc6175c4d3807d0852097c4d0837f134a04ec1ab834b1de2134483246638c2e4f2c4d082bb0512114433154b383ba)))) (q (q (ReplayFast.packedGroup 6 0x22de2b288b69f7b52e44dd83931f7a4c0c4d886a30d5e52e44dd87530c0606741bb5303a6063ef435784b1297226eca4c86030ca626ac219839504f20ddc4dc81850c2a1c44a6dd17d0a4d53268e491d0a91f1c448be91d0a6073ef435194dc9f7b52e44dd8fbd29b54bd697491a523713ef6a478fbd135e4c0c4d894b913765384a6486d70a860f9c97a89aca9c352e437189baa91f52e44dd86e3291d537e38892ff0de5523ea5c89bb260626c421994c89f7b52e44dd86e129323ef4a4789b50c7a16dc17483930ea61d3c30185fd06de4fdc38f89b90c2a1c4446c88d7112e21a4a67c5970de60f842868500a91f52e44dd86e1291d3ef636a94ce9f473e5c7de83991f455376a5c91ef1375536e4da94d38dbe523a984c6410aca16dc9845303a97226ec1c994b913764c0c31d863d0ea61b7c4da5303a9a626bca5c89bb260626aca6cc65321c94c0e872827913721854a4c864f136a15942db93030e21535e42c88d0a6074c0c46c54d3a9a652e44dd86e10c7647baa69c19d0a6e43e421e89ab13521274a6954d591b221dc32f54d3a97226ec13c89b90c2a1b84a4c871111b221dc32f85b7299f523c4da54c99356530632991eea38f14dc22491c6a97318fc13c89b90c2a5324a5c89b108861b4ca6786af2981534625f8500a99f110c13c89b929321c4446890eb233e0e2ca6088f111ea1314263819d06ee09bc1388030a98f4cac8cf54c1833a14daa5cc2791372526430a87110c7e2364468889721d6388c4d794b9298e26d2a5cc63f11a243ac71189af29721a8c47a88f1098653241fe939127ce4792a5cc63f11a243ac71189af2972533ca6089b4a99f18fc46890eb1c4626bc46c8897298f1b642db94c6a99b0ff437285009c471b6c71154c984f226e430a89ab299253348e689b0a99b09e44dc9499097e26bc99591aca99708b41a154c984f226e430a94b9135647b4a4c932b245246b44da94c1135d530e3739118a98315b49fb51ed84f226e4a4c88f111ea1c2c2a48547135e26c425f91ed033a18343028449238e0ddc358838b0dca1c3c4da54b98da652e434d869504f226e430a94990e22236446b889710d253044d88545239a26bc4d594c3298e26d41fe932d0a01531e41f94c584424ae2a60c279137218fca4c86150d361c4446890eb233e0e2c34e94c1297e26baa61c5af277e16dc4da54c1a35a4a7c4d554bfa3da06743068376a97708843fc54b984f226e430a863f29321b4c99d54b58b761bcaa58d34b1359523e1c987eaa29f15b48a751198e164462a40c8e510d21bca9e5d23511d6467a8edc3490c8652648ed85e10c36188c4d989a10696269417086cd042a0c641bc89a7071a1cfc4688712a3b70d24a4c88f111ea1c4438788d107160e3487589a724520ba48cb89af0a9215144d589b1088606741bb826f04e2476a9a1d35111254a7e0ce8ce4a51708bc19f5203888612423aac64b072e1d52834c61f069607f4a474ff38b6218f48dc48efa9321bda470c27913711fe61f083fd0b3626d23a6c2e10dd20d02393d48b0de51c6e37993050b2d198e32984908af70fe424844cf85ce45b418f43a18ff2230213cd49904f21b2436589b3135a26941d084cf0eae1d6c38e871b137626dc369863f069616ec30986f5118e49ec43b85770af219848dc83bf079207dc15a89a11352511423444cf8742133c39a86370c5226dc4d082c90576407a267c4cf134e09e436489b3135a0e848d589a90792187436589a50d3a5264393853b136212d4218857b0afa221443594808af723c40fb81fd11c22682267c4cf04f21b2c4d282d50e061b244d989ad074246ac4d483c90c3a1d342b194990e4e14ec4d884b50fba22142bb85bb279626da267c2790d96269416a86c9136626b41d091ab13520f243a685630d36526439a86370c5226844db825f03fa16ec26788850af5133e3819499225e1f741b384b5030a14c44d843a184f21c7c3a687290e561b244d986cb134a26b434a834b0742269c1be89a10c3e198c4db89b3134207f430f949911e2133c463927b0af216bc2d989b51fe6457c93f44cfa9321bd497e85af11dd0e863a6949905aa0e8440388e5099e26dc90589bb071a1f868cf85e906c1133e16a87030696158c2dd86130dea231c460927b0ff222cc2bb84cf05fd0e8616a870306961d342b1949906bf1fec43488b505fe133437b42798e0a526413c87570eb626ec4db86d30c7e0d7c4d8853b07421cdc3f089a706f60df44d289a1069641a49a185af2372459e37a90e390d222a2834c2bb0c320d2c36990690fc6206414183a304b60e2c9015069869652643fd886905fa1bd437b82d30b7616dc4d989b50ad61b9c35884bf135a143c4d747e18c7e1b4ca4c838d233e239c47288e30fca1fec88587e10b5e16ec4d9858b03ee41a44d2837f21c626842f785df227f0aec141506986964a2a3f0c8e510d2239c43b949923721bd44d0834b20d10e8631f86110c6e18bc1d089a11366269c15d825f0b760e3439f88a50cc10d7e13c875b136e1d5c4dd870511e223d428e835f134e0e8489f85af0b7616dc4d989b50ad6162494f838b05d21b9c35883b50fc24f348fc811909911f8689f85af04f21d5c4dd875b136e0d7c4d383a10b7626cc2c4856b253e0ba438285b7136a1b9c35883b50716459c4d082bb0c32) (q (ReplayFast.packedGroup 6 0x32946e74ced8c6e1a64aa3837f104e05fca7a837d0d4217f4302856b0ade1cbc98e853b07ba54443a58def1a86552c2488ced1bba36e46608dcb09a213846018c0d0a8e2f4aaa5c56d0ade100c6dac07f06ad350e35588ac99db15ac2b783dd0bfa1a843a586050d561244280951f03f63754652c47b09c22f4a0fdc56b0ade0f742558ccb1ba2350c0b4804b03f6139c67681bb037236d4652847d16b20e345ee41fb88322e8c5908c0517a607ec24f877caa3f552ca8f8dc109a2332aa8fc47b09c2547aaa5ccbf09a236daa8fc56b162e2e544f0951f17c1484658d8bd7024e2792413c6990c6e209c90895478aae154c3975211a422209c1bf86990c6e551c98e8def2a8a55440d98dfb2a9633c2aa8d5450ad615bc1ee8dc7199e343c26895510de237faaa8c5fd0ad615b4a9485d11a8e19e417d829d137e069c645554b8ad615bc1ee86a10d5604f428284e51426371c667952909a2351c17d8b20aa8f4844392875b1bce15b42b585d10de237caaa2c179027554665d485b3174d54160b184e524db050c93685149d1313847444827904e4846aa38d96941f283c2db85bb141927162fe875b0ce5209e41389c50eb654624e2d5452a9648441bf95510e4a2714a829508aaa3333ca7989c5053a55360d48c8aaa9755141bf921102d6552c392875b138a5534683954f821604e2aa6c1a52a0a3212aa5c37f0d3209d498e813b027201d4012810b0182343c64581a52a9548464138dff104e4842aa5c0e3010e02bc3c2c78503b1209e2b5856d104e55263ad85d0904f209c2b5856d0baa095ca794827884e108c214807f00fa0dfca9485fd0ad615b42b8863704ea17443ad8679053a04ec1178dc71a8e322c6f78dd51bc6333c6b0823d08a207844135545aa8a34b2aa3c7251b2155163928d24aa8715ac2b682590baa01f41ab54f58ad615c4a7a55198c6e5462aa0c025018154fe4e185b3138127161a589c49af70e7c6bd553d8642469aa9dc15f028554e641287a8aa6f012c0238ce0aa6b068c68755338ad615b460385b3180954c635086ab0a0954be6f386f11b21284e6ff8def0de2365a507c56b0ada284c2d98a0eaa5b034c24b552b86ce17bc29355298ad615c4129821aaa4f094c15652db8c3a0f2496d552589a2371aa91cdc709a237baa90cd1d09a2348aa8fc127079232f2a8ec56b0ade0f6aa8dc8f111ea0202a8cc5fd0ce5545e16182590ce95456126833ea4ab1a843569254a6ff00fc9bf55138d421ab4a7cc56d0ae253e2a88c17b027554362b5856d2a1a27daa87c06310520f42a86c9f50b6227ca4e2c56b0ada27144e185b11381542e471910b06c5542664281a9198d541e6ca839f1af9541614e94feaa0715ac2b79501884a0f6aa7fcd251b220e7c6bb54fd9a4a32140d481a5198e4d0c68354fb8306020412a8251055953e61178342a9ef066c0cb91b2a9eb094410d54f39a5a365c1cf8d80a9df37446f484e719d953b6124822ea6ff042c04a91b2a4231c946f94eb78d921cda757c63f1d471b4c8cf4e978d9a4dfa745c42324210cde02383371cf51df63be85149d13106423d83e92672129a739c32129ce253e3198588866f0124745804b1d4e0cdc1978e97129e53ac7578e73084653b2739c6cd00923a2c0258ea7242253b24a7c04b1d4e253ca758eae929f444473980491d160cbc74b833700963a9c4a784d11d46107c75b494f80923a2c4a782fb1d120c842c194ec9d6f0cdc0258ea729e21604a778eb6a423093490854f187620f6a433c82510cd53be0248e8b065e1bc474b433780963a9c19b94eb82ee13e4655c4210a3532a62218496866f53ac7438eaf00923a2c0258ea7195632a419c833b066e0cbc74f91790d6213fc74b83b909920e64749824901f253bc2038443092e193416754ef80923a2c0258ea70b4a53b63788eb6a9d701247458339065e3a7c1cd8e9689ff13f427f86b0a9d31ef43cd8128a9cf07b410b54e181ee450aa5dc2e90dce0d02a58c2ef04de0dbaa46c59104a616229a1c17d026547b635b948ca2c3013c02681d091df06747de91608cfb23bc33e89baa3b706748e3c43d0a7214ca33ec279137219f44d786db11e223d4174839122c226c42a294b0a2c306744d083769f7b1abc8e349a18c1a09bc13888c291df3ef44db87f98c9647c233ec67d11de26a233ecfbd136e19f44d5864d04f226e421c87f90c36188c4d9919913411fe613c89b929324d0c33e89ab1f7a26dc3268439092253844dd9393136a190c36994c50ff123bea7089bb1f7a26dc369867d135609e44dc94990c421c4446c88d724f6225c4349161136a190c8ed88ef0a1a056495c94bb0a054586a4c93bf0b5e17144d99161135919f6a7089bb0cfa26d436c8279137247b44d893351359539612c94e382fe0d5a8f6c279137253844dd867d136a1b64a72949923aa26a431087110e1e23441c590eb2452538c8f65335896a4cd2a72c4b1097e26c44d693358a8e4cd233ed4e1137609e44dc867d096212fc4d8854726a519f6372856d29c226ec13c89b911e223d438594e50d6219f4468886b21d6206c4d8819d238d5396a7089bb04f226e434e867d11a221ac875881b13620e44a5f54e38d3a52faa70cfbd136e192c37091eea9bb18a4a5cc37b27694c0e294877111d246b233ed3b7135919ee33e85f30cf5) (ReplayFast.packedGroup 6 0x162aac2d3e50255560e04e80d6ab0307648b9812aaaff08bc01380d6aafb0234065557b861e5442abcc2ab056203dc060557789ce33ba7e3cfc7045d55ce04d91b2aacb1aac6724b2f81ba2cba6c2d5651b0955b606e8c9caacf1974690550d89a25432ab1c17119a5556665881691a45305e2db8c16aa930574a9fc0ff02814d9e35086ad037a06e41a352858ada16ec2d98bc70792307a69fd5591b8a104c6f04d319a624a146a24cfd8ce21742413c16d02ca330a0fdd2170f3e04aa032c1fb104e558cab78cfd0d5a07ec03286992a92558c4138299063255ccaab8d8527ea54fa67ec0652ac607ecab98cd999fa069463c406583f6181c31b806519b20ac412782ae99b318dc0fd806500ee1a64abb873680cb18dc34c81fb0e6e209c66c80652aee019c01086370d3207ec30386ad0ad615c4158956b043533662b586370d3207ec41386070d5a15c4ab38cd900ea03dc9b34cd98c6e07ec34c873719b2181c69f80812ada55de29f9428aaeb50943b5556d8c6e07ec413856b0d32552430386ad0ae20ac410d831b02fa3614a9fcda90de2368269fc041007a0ac266cd5492ac6209c31b869903f61cdc30386ad0ad615c4035807300f201f403f84092ada559c66c8d3f26cf0ac410d942f063534fe14c937f0d5a1a6418c8da91b0a5594a9f4cd9aace09d46d48d85048a05acaba8299012a50a49bf8d372366118c9b395650222366c6ce8cd90aea03ac0238d3eaaeb50bc65255678c0e1ab42b585710d320abc155937f2acd55b6ab1882703f63614ab681fb2ac655ccaab807d104e1a643568cfd034a31e414c8319027555ce0fd95490c6e1a643988da90eb6283aab8c087015d55be6c2956d873e359a66dc56b0ae2336aab5c135063555a607680df19395146a28831aaacf0c6c10d5451868205c60b89450aacb32e417d8d36aac718dc34c81fb0e621cdc2aa8d18aac301ec107813a904f209caa4c56d0ad61a6431b81fb2a921cc2aafc3ad1d1154fe2b5856d2a7d55762b5856f2a4934c611f82391a6134fe69f8204aab700ec01c8d38aab3106c20b8db8a4a3078492855579972068c67e555582f650ba413c6370d3207ec39887370aaa1d6c413555181c603ac64054318f3650c2413c63703f6181c41382ab056209548c6554b804a04d2a92c46307b94d9e01b803b1979209ea7a830b03f6209c14c8d19194a283c6d44ca598f206a465c48278c6e181c0fd82af29ea0c2c41386990e621cdc2b5856f0a7e15441ee8a0d28023674075842b2a4a3684a7a830b04a201041aa808123ae32d401b8d73016e46cc07e82f302da3294088953726ce05b409684d11b35500600f8065018132d62fe8605092232d2652c5fd0c0a1244a7a830b05e6094402086ab0d5a0d5404080d901de02dc8d980fd02360cbc64b8d73194a32d665a8cca994b00dc90b879f025204b42688d58941b1a8435585010bfa18142488cb11a42347c6919521194a34a2413c63703f6181c4138a0d0556463e18594f4941b18dc0fd882702f6181c12a83570616463a413c6a10d5615b42b78a0d0802101c210954b0c6e181c0fd9551055e15b42b78a0d0802107c210840900f2101c34c87372aa6209c04a8c971ae6137c68c8d9d280203acaaa8cb8992f01240228c96904f15b42b7840100f2209aaaac03702ca1df43bd84d10f7e35640ec55538126035aaa8c56d0ade2834200954d80fe01e4167554b865e1412506c5fd0c0a283412a84972a8f03cc1674a0d8c6e1a640fd87370c0e283415755259b3a106c20c8deaaa3f19741604d739ae635f411a8d5e9ae7090c11c8d4a941b17f4302849713e703bc04988278a7e03020fdc5fd0c0a181c2b5856d0ade18dc1bf882703f627cc0c18a0d0e4a1d6caa18db528320d5c03480710462095412594fb2a2235cc200849707b6024c23480c09ae737c430285fd092232d46e78d731be5545e90b91398f8207626b9ca0f1aee10446b98d210cba44e26b9c04b006e05946b980e9242e03fc27494678f52050a89cc47b006e15b4a338d131a96059489c4cb58ada33346608cb51966197465f946788f616545fc4a0d904e27cc0c1837f29ea17f430286070ad615b42b786990c6e4c749fa83dd2a8636d4a0c835700d201c4a7d80c10126125c2008a0ca423068c6844d599a3a068c67f4d439a42068c6814a0d999e17f430284910ad6351c6e38dff1baa37ec6f1857508f648424f9cd4303f634b41bf88271b6a550c31b8d432a2215ac2b78699263a0f74a7a85fd0ada15c4a8f92832a2e19d42008357053a056c0ba822f199e519caa6856b0ada27cca928d3d1b7635642ba8a0c93e715ac2b689f50b6627caa33cdeb1a8a33bc6e28c891abe1054268823328cd547e1bf88272832550c6a195110d324c74667951f2a6b283c6ff551f835254d4a148c8aa80337ac6618d050346283a6dac07d1b693f4632e8d769ae735cc8a49509007a0254674804f022246ca6b9cd0719d2068c8888cc69a8707ec392855a99db092c1174a0f8ad615b450741fb904e0df41bf85fd0c0a1aac2b6856f0d3218dc0bf954719da1c943ad87572a860d5c456807f04aa092c201849103f6375c6f48deb1ae635646e6865d08f62fe20fdc17f06ae15bc03f86050ad650042fe86050ade15b40bf835700fe100c24894f51fa254446ed951f03f6))) (q (ReplayFast.packedGroup 6 0x51b4acb8e3880ab052479b80552006091480e83150846404c214901709ce109c80883ad202a018402e80fd02861ea441783e907db11ec80d431580aa400c122901d047a3f9411b8ff90462359c6b583ed021e0c5434a949687db015480182371ff208c401583ed045d219e26883ad288254e41e743ed805a0154801823d1fca091480e942d20223b8c11b8ff902923cdc2d2901307da405c1a6886687db00b402a9003047a3f94122901d285a404411b8ff90b4a404c1d6802b046222f42d18593286a3b8c0a48f3700b2359c6b583ed0a3606047ca95fd0d620464afd55fd82923cdc02c81172bf73da4ac7c1a32b1d0fb60a48f3700c2017407e84df07da20443d68142abf3060492f48bd805a0154801823d1fca091480e942d20223b8c11b8ff902923cdc11882f305ce0c6c8ae88bd0d9a16942cf85d9202618b4433901728c24062a4bc02b045e0bb4a4b55f18526118406054e98b0a1752433c4e700c20174a3c84d110c5133e4338514860753a40ec4055804a008400c802b005a359c6b580551fca08cc11f8ff9203a0cc426785a506764b0474593ab0606518e0c195ba860735ac6b380551fca08cc7fc833105da00940158019004200b411f901d099e169419d92c10d623a2c2c0901101fa052479b805d09be0c0c0a144cfa02601547f282331ff20cc411f901d05da052479b806100ba08c407e802500420064015802d1ace35ac2678183085257a426f92c102861ac43d4924d105e40441d683ed0b2617549d595ba899f404c80b80fd02923cdc02e84e702861e943f9879b24ba01547f282331ff20cc411f901d05da133cafc9011075a57c4030805d28f21344a3155f980b200b46b38d6b084e0f6c1eb8581089a45b43588ee302323da480c84631c7257de0d395d0899f01547f282331ff20cc411f901d02923cdc02e802d1ace35ac17984cf0d9a0c3c7719479202257ce21383da80ab052479b805d01fa00b402a86e706621ba47fc8239203a57a480b833b2026139c0a187a50f361fccaf982f306163b8ca3c95f5a85a4042af9c061046200ac10d85730b0a40441d683cf09a257c6a888ee28677108c2014303abe2405a02acd6b1ace0bb419d80550d6208c418181491e6e017407e917f202e050401582310436161c80895f18f5a20cc0a48f3700c20174abd8ee309a2406c272851480ab052479b805d046203f4015869b021e130c08c8ee31ed205043d2879b00aa405caf8894f05e604a40d195bf1f29253e10b894f043557c60c195ed884a146a02ac05d02923cdc07e81410f4a1e6c012805505e651e4094901103463e54af7901880ab01740a48f3701fa05043d187bb0f4a497402c8231004a00ac10b821b04ea18cc2c4901900aa3e540d181d880ab57bc02a95ecabdf069caf6ce392bd703d4af2c46301810ceeaf2833aabd3060caf455e59ace35ac18a8ee3005a0bcc1818355098650b480895e5202e57a6214851aabcb052479b805d01fa54fea3c84a9a8de1e6219dcd671ad60c5477182ed02923cdc11880fd0056086c2c185850d62404408c8f690676060c0bf90171f2a13440d1953e867708c41ab41498462359c6b5814920060cbc1998ff9047208cc80e95db1fc905260a48d671ad608dc11e82451ff23f9480e833b0951578e07a80c0abc3068c7ca44a9ab2251f20a4c2310212578418b802b02260c6c366821904ea00b4af2901d285a404480182371ff20bcc77181490672403c254839b1f2912a611b8ff91d16404c11895e30042006404085d924be03c432b8e391d1a405423e84a8abc3579480e95e10462359c6b5832f0dce3fe4aed82331fc9579e07a9142abc3578480e95e5847209147fc832f2005578617981091dc6018402e823101fa00946b38d6b2bca51f436695e10ba9579608481130d2a0ccc18d55e380c2017407e80252bc301e42118429084e404c80a901720221344096879f104a1264aefc44d08a257760608e38abb70454015947d060650d2aecc4d12baf0f5c80853ab85c24eaaaeac3b1083e0f5aae9c0e708a202c2ae8c0870161573e20683e8ab0b057c9308142aa7f0574ac2953eab9b036c22884812811572e04280db0199572621083feab8f03fcae3812d05e6506487455c78f321e8ca9f55c5812657124ebc41308a206a44eb92770a862752ae2c0ef0181570e27483e8ab830cb419186b08ea3194c3a855bf8aae407aadec413094d56ee12c8356ab73042cac5544b8096512aadbc01900420202adac017003e0202186d16d02690c0e18683030d6156ce206847b094d50c692e9430ab630ecc1ec55af88c60f5a989c04b075a4c4aad6c2590ba956ae32885aaa8cb0594a324097812e02643074b2d81fe2cb2ad4c481019950b6213942ca9cf091ca7355a788fa03320fdc03703f5569601b8169083207eaad1c3ad0b2a0faaad0c0ef2285497e01e80f5010112a620980e108a2021492f84a8ab3f194c3a9559d8dae12cc35c86f7117e211c277473f871a097c39f434586fe0d12acdc3b507b956663139282891b1234247860eab2f102403c881f09321134060559582020bec09440b384fa02caac9c02f07f208ba144c07b00fa16942eb4281850217841445433884e50caac8c5830641563e0af810324c20502ac6c12b10c7218c28a558b82fa04d2ac4c23303c2080aac3c25904a2) (q (ReplayFast.packedGroup 6 0x526771816502d256fc7ca40c382ae146a02fcee30042017c061816502d23e54a3a90168187017c2d1814901863f94771803700aa008400c8225202e10a4a3a8f950566020428d80d901de137c746901524c222ac79b811109f23da4809808d081a4dd4ad342b382ee060c79b900305f603f413fc4a90251089602f81491dc6015407e802d011604ac3cc879f0fa6209413f844d2a72404420a849907a20f2c80985730026108c74585d51ff2164c112427f9dc605242d1805f005a022caa0805501fa0be2045c4d12022406421395ae80bf3b8c0a485a31c72022c159805f202e03f402a960304fd0be606c827e80bf03f40168429249a404402f8f3702ba04ac3cc87a302ba0a4a02fc4290b46015407e8021003205dc04080d900be07ec20594eb2025017e0888f69010e0064214802102ee020402f816502ce3e54801960501e257a480a8e8d09be13e480983ad10390ace7718d671ad60acc0ae816902ce3cdc80b90032a7e51f2159ce392c0638e4045814901fa3b8c2d18055005a07ec20482b3089a0be420a95d685f33b8c0a48e3901160acc22685a301fa01540fd840902561e643d1802d202e575c204802d1ace35ac205901328d651f41498f368567168c07e805503f61024095879f0f1200b46b38d6b0162021c7b48119022e1ac4159901728d6404c2069014856703f402a827fab4a4052045c5a30292030c7f28ee3006e015407e802d1ad235946b38d6b0566405c0b484d109a61334808842707b60f5c2c0844d202a039c20c92170eee1dec894879f24ba211413f827b025202c417c808701163da408c81170d621b443f684af0c82129a2d1c047286a3cda159c14901863f9477182b32031160ea3e84fb0a350ace214802d1ace35ac1598f3702ee146c2a994eb09f63e54809947d203640540b2924d08f61034808845124ed0ace0ae80fd056604a417982fb28c6400a159c5830f3105260618fe51dc60acc0928127285a576c71c81a71ed240640888119022e3cdca718149008e00dc02a802d1ace35ac268901107b640542b9858101ce106435892170eee1ea43e495891ff2168c37494410676404aaedc025004203d40609475202e1344808953988c64062a3ac4292bf150b6092803700aa03f40168f95034606a47b48e3920320444a9c8f37008e05242bf90172b5e404480a8413242e1ea4a9d84df2bd21544874457f89a2576423190108567030c7f28ee30afe457479b942d1f2a4064a3a90172a720acc0ae95c7808e00dc02a93e2ab031ea40a0547582ba03f4a3a829303061e94801879b05f604b2a3ac15d2b6e1544ae3542d9dc615fc8ae8f3701863f9480c942d2b6e51d4a71c553202d51d680a80d902ba011c01b805501fa106490b879f025a0bcc17d94e3200550b677180c30afe457479b942d1c7205740238fe5006e015407e818102fe405c80182fb025a1e7c3e69475040a50342b98ff92c023a2c809547580aa02a490b82b388324052154c2a90bf60acaa16c15d1fca015407e80250042497c07a9143030205fc45d8275202e400c17d812d0f321e7c3d187cd281a3fe48ac85a52882404a8aec02102223da40d181a71f2a38e40b9925e8aff01e420484230852109c8099015202e40440b481491e6e04442bf95e11ed10526214901702d2108c809840901fa57f40a4457f806e015401281111ed2069c71c81b901823a3422695da81873b8c01b8055004a00840618f3702223da42bf915d1f2a05ccac0942d28ea069c71c901924be03d40dc80c12bde108c746844d202a404480995db81c24c4aa16c02d285a404426895bfab7e405aa3acee301863cdcac0943522ba3e540b9857f00aa03f40128019117a07ec80880d9228e404c80a947501ce1134aee55819ace35ac0b48167202e400caed953f89f657a2a1ac02d009601248098ff902ae108c2d28402a2bb00b4afa901501863cdc0888f691dc603aca1a901702ee10a48ae543581d6068c0b280fd09a256028aecee302ca030c79b8d671ad615fc0898ee3006e015401594eb0a36404c26f84fb009651f4aed901b0ed650d48ae847b1056164c1f7457f917a15fc80840c3917a4044061857f8826405218ac7bd03b1030e18a90131dc60574023803700aa030cb03857ea7c71dac2c1c7a3052515fe0ae8047006e015400c914705261ea4afd9216852703f40a040c3862a404c45e90111dc600ac80b953f0186085cb04857f0ae61344211815d008e00dc02a80fd004a00b46b38d6b0b060f4440f87f30f461ddcb05829301824f8cb06c4df0285582eb018e388b07009422680c10b0558260ae8047006e0154b03c0fd01b251eab02c07524be160e71c84512029030ea9f85830ae63b8c18a9013117a4044268815d008e00dc02a802500320bcc173821528f20c6c3cf8825242e0f4406c844d228e030c0bf8e3901c63e52a9fc8bd20223b8c0ae80fd0056086c179953eac07039c80a43cf82ba03f401583ad09a25804a3c82f3043615cc1e795fd103d580607e87992bfb1e8ca1f4315862a102c45e9010862b3b8c0ae8037062a405cafe95ff89d2406aafec429008e015407e80210032050c3d4921701b20204afdc1812b2f3e54a9cc0eb202922f6016942c862b00ac01695f528821e943cd815d10ce51e42b982f3043505260ae804700aa009421390152022) (ReplayFast.packedGroup 6 0xefc2d782252026017c03f802d0b06160434a86f1200609447f2858f0aea30122c1c115202e017c12582b2822b089418790128227043479b8113022a00b43e99014861f0434a758f36844b043479b805f00f601fc0168d671ad60894207840b0822405c808901d249a160a112c0c3021a3cdc0848ee302223da402f830f1ff2093480e87cd03463e5411290148f9b043479b81091dc6017c1878ff90496400c1238fe505f6093480e80c302223da402a95950f321e7c41587cd20364984025848322ba3a32930c3ef07d2004ca1e430f861e3a34025915d8186043479b81091dc600dc0888f6900aa06e47ca81a32b2e545a187d01b0906012c061810d1e6e0424771803702223da402f807700aa009493083ef0b2a407412982591fca400c18792170ef21e7c3e7959522ba069c71c5261821a3cdc02580c302123b8c01b805510561dac187c0e12029030e0868f3702123b8c02f807b00fe05a40619016821b043402f807f09be01ec18788678a36405a2c0c3ff2b56100a266c11928710c3e266810c8303021406d80b0821b4054086815d1dc6058480181811f2a0c3c07e8146861f017c12c901d04a23f941258ff900fe00b43d587cf061e40442ba958905e65512187d54507ae0f6c187848f8c62162a086c04700be01dc02a80fd004a00b42c08ee3021a043c3e9848f02861ea43d1921728da00e471c91432ac23f92247c02d0b023b8c086810f0fa6017c03b805501fa009407380e11c723a348a195c504ea11340a187ab0f4a1f3c3f9848f1ff2091c1268fe5203a4064af290110aea0f34100c0130401123e07e8d6b01c23a340738e391ace160477181430f5220bc3d587cf00be01dc012914304ea01ec02a886708ea4064af290111ad2404c24795f11fca5034179813a9ad30eb4ae7486780be01dcaa9458180be01dc2c0886701ce038471c95531d19359623d95ce90cf160402388670f5200dc02a8785242e404402f807f005a106c206901d202610042e395f28b0300dc023805f00aa00b46b287cd0b021e1490b901108364074126825304b23fe47f2900303c20bec10185732be516060708e8d01ce38e402d8d650f9a20bc0c08f9500be01dc01290192bca40442c08d691ff1160602f8077004a450c13a84751ace35ac2c08fe504a657c480e848f2b46404a2c0c05f00ee015401281e122ba080480185750b01457617d940d04ea450a6b4c05f04960934801901d0de256fa6b2c7a910cf03f40a1458184b240720c0c04700aa03f4016815f03023da408c811702163b8c01b901501d61f4c9724181a02a011c0af80fd2a761ea40c087a524ba017c03f8055005a03ac80c8785202256bc71c858107ad1e1601d8413242d060602f807700aa009401681a3034a3b8c71c810d021e0604808803b202a03ac3e9921680bf017c80a44a988ea0ffa02fc7851f2a017c0848f37021e043402a80fd004a00b43e983ed1c7212a401d901110ce03bc0c0486780be1e147ca80eb02123cdc0af810b1ed203f4746886720264a6c3f64867895200ec808802d083e0f5c254803b202203f402a805f02123cdc3c28f95005a043408787d307da54e471c44a9805a017c086810f0fa61e147ca80eb02123cdc0af84a8903b108404047ed811a569a3e9c4090836103480e87d320250fb601a80eb02be0fb23e9cd671ad6104c20c9011202e4934a3586b08f0b40642aa901e8b47060471c4581889a5742269c7850161017e0a9805e879f13448089019083e15fcb054293889a129a0c0d5e520310526408806280bf3cdc023805f203a060480b841d02923b8c01b805501fa0a4c80984e7079e404426980d925c90f3e0c0901700be407420e8ee3079e3f942ba886689a7405402f901d0302405c0a48ee3008e107402a80252032579471c942528d90a4e79b805f203a060480b841d02923b8c149841f2022134417c84cd89ca406a17cc515284a2182149cf370526011c02f901d0302405c20e81491dc600dc02a802100321ea490b80d9010240540758f9502fe0ace378900285273cdc0a482928303052402f901d1dc600dc02a80fd03023e54159901308424054075841b05f245741f68f3685f3017c80e9015083606047ca80eb0566404c21081491dc600dc02a802d05f20ffc23a84cd1e6e04440bb8f692b6e034c746804526ea377a266c0eb2b8d12a602a80fd07db011ca3d42f981d613e479b80472a2d0ace80a81811f2a0acc0bb82f91e6d0ace77180370096017c80e841100aa05240c08f9501d61ddc3f992170f3e03f4012802b056656dc2129011075a577c1e685730aea0be47f28f37043604441798f69034604a217cc04b00aa017c80e841102923b8c01b80eb27c50ace025805500be407420881491dc600dc0c08f9501d61dac3d1944b0f7e01e41598f372bfe22aa159c1811f2a0524771915d03b1060680d82f920260acc79b805f203a405420d818102923b8c274847b07da109480883ad07d220443d688aa87db11ec274804700aa008400c925f010238e406c80f128da4504746878d2b4d0be61598f37008e017c80e9015083606040a4805500420064210925f010238e406c80f128da3a343c680852b52406a159c1810042006415990130842077404042b380be407480a81491dc608960888f69006e01541f681b91d1a0384a2587911bbd))))) (q (q (q (ReplayFast.packedGroup 6 0xd1cb1bc14d06ad58d63ae838b0fd658d40ce9161071223bc366807300e2010c02085d70b1d58d63ae838b2c614bde29392f70de958ce03d824b026a0c722bfc6b90afd438e87191b8ac631fac38582e90dc647c49178603236206541c486cd27564a2c2649197060a162c2c8842725f54a2e366802f076a517ca468305251558be09386c710de21d442887fb0f72136c0d583bf07364f142c85115841a4452b16c591291a085ab15d0391dca58a62689026ac4f18ac3268439254e1244ad094f108d9589621c862b254e568423745f1886217c443f923510e2233a98bce230972151498b88e2ac470254062545b8a7e516ab0fc2e32c3d588636594b105c64d3c1b8961faad6042c8908c57063555ae17188a7043201ec128956aac3b18b433c561b81a6124a991d29d11a244bc87586bd0c364c8c1b2868b0bd2467ab0cc2b50cf5585e30d86bd0af158560d283a6ac271b4c35a8817102a4fe63b690eb27f21c42b08c5310a66131c2248030ac1f08b40fa560b898a111c2975609841207d2b03c6e702b20ff49c8850b27ce130c8f256058c5610f48ea96038d56183ab00c64d092d57fe2dd95fd968e3abaafdc2590bb1521631f86131d5e16eca4255f596de27dc0c78c12abb723442f495daabe312fc45655ef84d64422436c62d088621b2458c4bf23a91cd639a85f91161459e8b38660abc3009c1349578a45718dc135922aa93b503c75753cd85aa527260bc5bb182d2cb60ae8b2ca72b1c2c9ca53138e164f3287ac6ff21e9133e20a84cea613102c98950698dba4c22362c6c520d1500e31a94028bcb05b42f252c38e164b0a963c053258d439e21890e6816b104c05a54878832521aa3ac41d28e94d6e35f935aa537185494d558582065612a4bd1d7292d12a636984a887db040c1f6559d8a1e56720a5c06f0295529632394a49b47178c6d15185896a4612980c6c32601565e20795969d6f14f475b559582ce56523f6c0e10fd902ce07280b2ab530384ad453ab8ad64eaa8bac24d22e950fe0b1943eaaff03ccabf540981b6502224cc40f093151e60b19478a5fb1b5497e41eb8ad207aaad3c0f72b4d0f4612983d0aa7f108ca9f4d6b86f635aa1e7c43f079d50ce1299432ab5f1094ad7540d846650328f6c61323d922de32288b691e7189c47953ef86fa4fba9f3c6e727cd502e127940a9d0303847404dd981da37629d2c615274920fe36c883e9157057445548a38db2228a4d3c67d134d568604995a0aaa705e4a174337808a0cdaa78c41f29e153660779552a8270e5ca6c47eb8dbe1faa9b2c6cd26c94c9620f9324a2ef107c8bb515f8082457a87ac56521ea478a173c2e72825577e0d48eeaab1b05a4ac655dd84420cfaaedd12f06c157663259492a76b0dfc9da55d78dc61332ae3d5d50b514fae9f5919eab870df48e255bf8a8e14929e5c38d031e4f2c1b24d9f8bb617846cf524984aa4922ad3c24f05320b42ad2c2570bb155ee0bd957aab470f5c24783daa9d31064076876aa8b718d439b43d1884e53a205ac0e708a20f44a2d80b4aaf755ec186559789c211ec1f45589808e058c3bd5583842e4e3c10c556180fe01e416352cf81e6035cac192ceaa7f169420040cf8902033aa9cc64d0cee538e2fc8496a90f12042535475848a51ae0b7877aa88318b433b543d81ee160a042c0db010a1204ad490fb094d50e62f98603055550d61d983d6a85b028c050860ea84b1134aea541385ca00c29f1c64d087218ac30753758c4210c422944cf899e0f2a9abc70b26ad4d862178452a5370aec97491a5a34a199293bc0dd24c31e44067524d9bbe040c94d515d8f1a1e8c066800b02813fe6329864f15853ade21e86350a5e1a6c39b4e8d8c5e3ada6b5d16b0d96219e2fd8736861f0c3c2344863841607d242ed36108dd1f4e30994868f1705e409a942f021e14d22d1c69d0681164e07a8583812a450a2bfc6dd0a1e4c22254c6b526750f3e05d80a584da0292187c6392286119a159c6490b5108963248676822b43ac8d6411387ce16cc42e410d836e14ca061c413075a11ecae1408b89264514aea915b0ca2125a02fc3d72baa0ecc248405580be01fc03d808b09be219c04584df0186043479b81091dc600dc0888f6900be01fc02a802d02260454aec9015089a40642bf8e3901ce57dc3c3878b0ef6208402584a70952404a08ac08b022a404c270901a822b022c016811500be01fc26f84030456017c03f802d0116137c20186e70b010456016810d1e6e017c03f808b09be100c2c980c302123b8c02a80fd049a094c12c8ff91fca400c0f082fb282604b2045c0c3021a3cdc0848ee300be03f411290130226045480e825304b20c3c7f29003202e0bec04588630259022e02f8115203a09347fc8049044a404c18790170226030c0868f3702123b8c01b81111ed201fc02a802d079e022caec87771c72113492e95f6822b017c08a90170b06094415945838b0640442d18115202e089480981130186043479b81091dc600dc0888f6900be01fc02a802d1fca1f4c1e795d9089a40642318e392bee1e1c3ce877b2b2a0124801824b1ff11f4e2c190110b46045480b81130186043479b81091dc603f4ac647cd8c4e162a2d1c10d1e6e042477181111ed2017c03b8025034e168a2c1c10d1e6e055c08a9017021a3cdc0848ee309a2) (q (ReplayFast.packedGroup 6 0x50841c58ae325ee501436b86c50d2a1cdc2a885551f320d24a0c83330dee073c46080d7109e124426b83e12b3a55243d587f58fea0e3a362cae30dae1b14a0292f728420e2c77383490dee29ec45f8221108e0d1c09e81bf2b3a13b41f0849b21c6591a773c38b06820cfc0a681b3045e3e6403f851a8423180c164838b0dce499c773919704224bde2878ae29dcf1b9c6da94192bf616a42d5822b065e0d5c03781db0062073c1fc80d684231b9c1c58341029a06cc1088c598a3632ac98c4a17840e285cb018c5906f209ac1c587eb282646c4872863b15fa067435c8af30b762be497b8ac698b30b24964838b0fd643942e8863b15fa0e2462c85510aaa2bcc2dd86130d86198481d8f9d11520e6c425900b0aee0c1c2688ee698b331642dd904098b331642db9040ac07285c3ae4c678b62319a97dc1710639316e30985b11fe622049dc4a17840e0e2c392962f142d216642c88a494f729ecb1b86d71879285e3ab837b06fa1c94391871f05d20e2c50b8db518b6060c1ab851b049647aa62dc2e92842316c8f5824b06ae401e0ed855a98b754441a492fb15c61b5c28786f711961dcc2ad81d307520aec5194a1785d20e2c8cb8c5b0aae401c50b839928a30e6c7cd50078ba6401c28d4a17a7ea1434174838b232e51441b6819515fe508457186d70dee22fc42388c710ee0b241c58a172c061744b2685b720160e747d456038e1615b4373865122320eec3074a1795c61b5ca0282c90e16285c2b686e72976446409e83bb09da183c31d964f0b76312c2a18bf6a8a346c40e681cb0c061834138814d29d6146c248807901ad316e174838b232e316a97dcb4514363104093850f1e31316e1648ae30a1e418c1cc903896830aec57f46c5968a29f462f8c650b661b1253dd637168229ec62d85bb0d893e661648ae30a1e0846108839907363e62916d6030a5d4166051809508dd401e03c922c9f4b418c77784d120b10846803839d1f49081e1c582110d921d5c1038e8d28b6154429d95ef25f5509e25a8526a627013c02681cea5f70e2ca58862f0d924bec171916b06e2180c3068271032a229c02093130d461b4437486e729861ae42489427077e45d41de806b00614c4e453804105c60dc40c282c922d61834301856b26ae499c98984b109920ed41dc8589092216bca28834915fe1ae4b2086fb0a1e29ac5f48bb50576127480a5641918e230443b91c92c9e179c2938aeca98757542c4948d884645d297dc62f0d920e2ca58962d2c7a4d041df94210ad64bec88493f72232180c368805f284f0b24a138c41291a30f2a13d4050dae143c26a885511921bdc1cc9016a5f715aca61420787161c94b178206942f285ca1085b721c6509c5998a071b6a4bec0938f1ca84f438c599942714d5171e2e3824f0b150eee1dd84c8ac5f0674469c8d30c1a14ca9ddd3bb1689081e1be837b0e4a1d5c31786c907161c2c80291b1030a054436886e90dce081cb17962d0b1245d4017833b08525904249562fa28a58bc24984252c8306d42ad562f8ad658bc307843900bd58be04595a1036a51542ad83d72c8600bcb1f4a1798ca285c53d8b41024e0aec7724207a84215ac32a860f085a081cb239649291b438c5714207a8425234103940521c62d1450d8c0118aa58bc94b4207966630c41038a06a91b314450b8b41040f12d4b17852882a346c40cc819505d20df41bd862f0d9215ac38592672232054401784c923d608b4103500585d215ac301860d04de0db4138962d2c7a523436886e90dce58fc8a2964109224012b27d1b9146559366328a7b1682509e15d834b20114016b1e963f2c8658b41df80432842458401883d322c20b242ad81dd03b6035c04081d12b0e04f4a139647200a59266008c550a863102802d0e3166629ac5da8be906960aec24e9004a1c718f42db850f0afe1bcc8718a56ac8f314461e854317f959060a996410679509eb249427179e3154b238c40a84f16dca138c3114d6281c5da8be9096a592e30c80ad093a439aa13c50f280a13b4a1386f2ac93314461e8bcb2c8f143c8c2564582a600c2a46c04305d21c2c933911925860ed4264815322f20d1ca0c914b237f076c0e5518787ae45d6a4685d70b11054631786c92c5a010c2b586b1099a46fc1da860f0992054419f94e722ea461a0a8c6c90c5e561c10b8357230e05448ba8346ac87146c0bb8183067958f6b16807f084e58f2b20c6a32a220ccc08d563fa3b208bab1ec2170b150846108963b87161d74b1cd1090c064392b1bc6d50c7a16dc2cc93050de958d630c8284840f0ba4933856b22325454260804129ce00c419f8347040e58da5a1c02d2b4508463ae838b2c6a09ac108819d11a645841bb855511de1a940e6801700da530406b4211ac6a0de41084b3f8e0212d445942f7a3b2162c87f8590842309ac319875d07161fac17486e323e2504c8d881850422545434d86b3167e1594b1c8c5317fe2d0c38084b508661b54293886f05ee143428788ad187d2cfe50a8c4f17f62cfc25a8433024e149c437885109ae143428788ad187558e61c5863305d21d7437182112a2a1acc13591b10c76504c56385b725ef4bdc36a8b3906961bd446388970b3222dc11092b9185d4bde36a8185086612d4548834b25ed54562c58591084e43fc97d95148423082c108822f067e) (ReplayFast.packedGroup 6 0x59f4373925e911f097c2d7858b03ee0c1414190090fc61f7c3788851225e40e4b3d85570d223e6c1cd83608fd35a3432b92090fce56743da82c90eba1b2cb43863505c21c1435c968f111e410477289bb024a510c80487e9063a0d3c4cc94330ba65a0c6255443abf6510c213962920715a3e90485bb15e95a3690487e70f6a28cab45d12f10995a261a98355060a517c2c5804307aa2534576808111620774af4855aad0f48243f3959d0f6a195c1648a3313765a1c71e80ad15715a1e06393e9018a01d40128095026a285a3f4c2e10cae16ec3f4888f03ee0c723f4c5bb0fd1567690486570fce1ed41085059a0b222a253bd45f063a0efc08e84da911b293432b8e8d14ee0f2444091ed14ae223442a968714e656740c789a2ad0f1ae492b911309624e0c53547b58cae1ed43ae52d1873e3ee23dac6cb05c218dc1bf83450a7e14ec32b87050f6a4b440fb8af50d72184c2dd8579110a21ac13c8ab915da5a160c79596a5a30c7c08e8ab915ea2bb425a92d0ad0710f4234513d8dae44f2b40c68b05fd59fe0759584acfb029c77281a91f36119c0ee81db07aa0202b3dc6b90b1241041df94b6a4bf38f492f80b9142e22a626681a0911f35dc82085d10dce0c3403e807b0bb11fa630c8579111e212c3f488a9050617a43305491a38e582c898488b8c3207f42dd94910af21a2c4455679865a55ea968c6b9079247b496884daa5db127432f48818c8216ec30983c9093a47b4440865e90134134a888ef88fcf48240a48aa68f6b0b849b28e972cbe4bb4ac386e721fd174e15d825f0c32195c25a818f10120e6c3f380a7015259ec14181f70ba60d9c40587712cf1174e16982dd063a04740b885d303563c9c3da814110a21ea47c0878509b559ee3ef886b2cf3149cb3bc42d08dd174ea1795530ba63e6a3f3c285035a1edc3f34809831e12d415d825f11122024403880b225e1f944288771102a58d429383a7014e10b40d48471077e136ab3ac1a31ee159ce7b8954f1ddd55e610a965b005255e2b35c1a709b548263ab875915fa1d5cb358397282643943f5863b15f21ae42db86d515222b1c1a5857f2c6e1bd45708221118e464c44b9208acd71d643ab966b15f959c617086cd042a5452b35c3970fd60b84a0986b90eae2b1c57c857f2cd62b82b37c22106920cfa902d1c723aa066c0cb9204ac130b94b04566d8c9e1b7c2d5566ba3d6465c11083492c6d59a628784d6accf096c43f435f8d720d7ab32c42507ad598e25a84330a4d58261349608acc317e430682b08553010401e82a8889f113c3325659a8be59642c5565fa6ca3a5c9d5965d876a59629c2c6d72709596e9b28e972cb3109c1eb5657887211ba808c3c920215956347887e829305243ac875b160146ee372927e835f0c040d781f72375594e9f1856b2c4d594605686250509588603d8075058d3c1e1c8934e9e033be472681a91f693bb6312887e840f09541634149840e05241c99621269e09ac3ab8a9105d21b8c1bb89b92a9e049c3f5959f1e020d2c7764f01a83236d478382e90332035c78081cf068e076c781c24b06ad3c060ba81590a3610147818f0109c22b82b27c26b05c60de41ba534f86f24d3ab26c4330a5148063209200ac430e4cb109638ac9326847de8374ac8f14c429986af0c1a0dd2b20c5af2c7b1b3488a5621ac7a0674b10563d8eae0b2496487572c420da43f596310ba2408cb1dd63b18ba16cc631563b8b762bcab10c7572c4158be1bb86030c1a1d4c3518536ac430e24b01c2e323ef0e4c8fb837688cb3b947b581a71c79117e22f84650c1d15f636183c90afa565e25a956a82930524ae1875ca923184ca48556b8862149aa57c0970181404eabc80950561404630985bb23da2204330457da95e15f250dc377039a17ec30695a108d905260a4875c938f03dc06341518be61804234414982a2081c164814887670ecc1ee484f8c6a486a0a4d603138e0614ab585510a7e1c7429d85552b3a052450d8c5f109e2f3cb0f876f005607dc4534149857605241c896208293553c771901b202e40547ca803702da106426880eb202253c41ee83df2956404c1d58db5203a012cacb9003048a0522aceca7714fa29cc52694778d86184c2dd84b5079210c4a3b8576aad7580c5085477a95e149a807c2bb203128461089018938f580ca3b959d0a7e1c742aa89c72ad6084402a49c7843a213c80782bb00aa3e547b48fe502723b8c0d18a1103fa271a433c86706e9580e39282c92b3b0e441089020a01f508453b8a391346293430985bb024e0d2c1e48577111a223c42a880109b61a4417f4151840e054480751158c62162488a858aa633083401852f7815a38e2871d0e31f294426b16963d07ad438e71c81a51ed1403e16483910422403a0a8c15106f61d72803c0631042129a802c0ad1c793e662c5858f083e0ec431883d69dcf0d2c5894b4186962cea53dc6d70a1e1bda50bcf9b1dca068c7b54211968228ca0a8c3890e4a18bc364820705920e44b17900502a21ba4108834b20a636d4ac3833106ae590c8034211968a28e415d9020840f285c10387572c75081e50b838b2bde285c10382112c75213e5a28a7d1436317c89b8bce8d8b014c1fd803084230e2c88482710c1a180c2fd82e906e25884a588359033a065410886c505d2465c67692b88d8b))) (q (ReplayFast.packedGroup 6 0x1afc30a871111ae21a43ff84b510a2466446c927b11a21bf43b58063242e1dec3bc87770fe220a43cf87cf0efe1bbc79b86410f5e1f6c2b38569079a136c0808129031a1d8a3edc7dd113604140f487da8f5f1bf42b196170fba07940ff477f8a3e1afc30a871111ae21a43ff885111b249ec46884b50dfa1bcc26a84d70d0e0404094818d0a9e190444d877f0026078cb0b83cc8cb31afc25a91990c2a1bf42dd85c10de219643b5806309aa20a41e68567001e004c21a82671135121e2b380130f8a1f72047c0550d7e12d430a871111a2236444b887711ae21a440f82df10a24664226886b0ffa121c37a86fb0d0e1444289808f252e14842f3944d0cbe0af415f84a7108a244c3bd408f84ea015435f84b50c2a1c4446b88512332113446e877311b221dc93d88d10dfa147c55087eb07162e6c320944d0cbe226c15e82bf011e244ca7480630f5e099c41480110026078c0c99617079a0e940d184da973718548b98b9b0ccd45ce48982bd057e3cdc3b544878d7e185438888d710d21ff425a88d111b2225c16f886b090e4a5c74444878b5e1afc30a871111ae21a43fe84b511a2236444b82df10a223743b9883d0a3e3a24550864f0dbe1fac2d4838b07c2121c1d1430382020594181478fa2e60762243c6410b8617048cc82bf0cba121c022957d011a1e443c7877b0f62144c26b8101024a064a8ccc0370076136a744c5af201d2e6e226949e903f113435f86150e22234443588d710a2236443b84b50a4e148c21685e7086a10ccb2f881f0dae1bb4377944d0cbe135415f84132331207e25a844d0d7e185438888d110d6149c2f384350866148c744842d11ae21a442d885111b221dc40f87ff289a197cb1486f2903f113425a85bb0b821bc45cd84d509ae0f3440f882b0f460facaa484eeacbf1afc2268e890c2a1c4446b886911b221dc3fe8b9b289a197c37d9629857e14448cc559da95a567216fc6fd0aca18f42db86d50b324f843ee81e706960d3c08282230fae0b7aacecb61089a015435f86150e22234443584b50a4e148c2f3843508665674744c6150e22235c43488d910ee225c2db86d50b2e513432f86f3057e3a22acecff923e12e6e2d785bb1735527e1d480eb23314f862db86d50de946be50f8aa127c2527a8d1c6310b194666253854f0fe221025cdcb9b201f2a5c54d93bf15412e6e7fc91a3233215b45774b6180aa14743868541235e2e6c5b094ad201d2d868d78b9b16c252b60c291f69737147438685410d7e185438888d110d6236443b84b52b2e149c2f384330e1a2e6c807ca3b070e0b2480751af8a3a1c342a094ad2b3a46bc386838514fe0d2c4048127134d46be0c291aeab3b061435f86150e22236493d964f152a1c1c2e986e32a57597c54f54ad8d7e185438888d110d612d4acb852708661b8c1cb959f155147de17491f697370e4c37187eb2b3e29145cd85b723712d8637186bf0c2a1c4446c8877143e0e5c87287eb2b3e18ec94d91b9093a16dc5b05443872658e29f0c38b0fd54e0e1cd81aaa4bf45b409c5209888614ca89ec49d26c120360d183a480ab482402a880d21ff1d6c57f47b586961ed282cc25f2ca202b4444839d035941060ac81c8a00752b49e84f378fe2153a53dc4d510aa1fba53bc1271011206628688ac901b482458047e7831e5a14368c80d06c9052625f86b080ab1ae490486570eba1f9c02a81490a7e14ec549834b05aa2ae457682792d0a049c9f0886e829348243f386d10292195c3ae86b914ee0d2c16a8279024e0bfc3fb87fb100221ac897881911960e8c1d487fd0716074c57188b123ea2bb40c284b52a5529de904805515251ffe35c913c82931b4402a87e72412195c3ae87050d720524549834b05aa2ae413c812705fe20243fb87fb10021c8c1c0886b1032232c032968507460ea43fe8aed0716074c571916f222645c40ac954f039e18049678ee48da301543f392090cae1d743ff86d093334724885888f8a4e22362f783648fff1ae4549827906960b5409382ff0fee1ffc400912f0f6e232c3fe8ae311622bb40c78363073a06aa3fec6b914f51fa625993828da30aec02a87e72412195c3ae81490da20e0444646d1a4121f9c02a86d08f6b0b549ee46d18cae1d7403286370e0a1ae4549827915720d2c16a812710120bfc38f87fd0fee200493d883910d6232cb428aed0ba62bd43da86fb0dea143428786d115c645bc25f81850d62141419396728f6b2ae430b85af0b6e19742c48afb077e575437393610b52194456445d3879247b202ac7e72412195c3ae81492b3a1ed42e985510a7e14ec2aa87250cae0b2402a9015202e3e5428785110a2626ec3f48ee302e204d479b807506aa011c0a280c720061e8c71c834f28d91fa602a81a303523da471c878b812a06822e9d2090cae1d74365968728b618d43f3959d0f6a1c1435c8149059235dcb46861904be1fa444790411376174c0fb831128660a0c7729683204e1f8c268886920721bcc2ab86d120b2285a2e9d59d0cae48243f387b50592052435c96872d1a1fa43ae86cb0c6a516c30c888f133240241a8834f13760b8418e81711e72011c2e98aed087a1e2c7cd839b23aa14cc258818514ee5a2c44449998cae1d7431a86cb28b626ec8208d770e0a0d4c1aa8305060e5a24a2f851d129a25241ea90ff0fa2) (q (ReplayFast.packedGroup 6 0x565c3b050898c0a1ac2810c39111dd3fe68fc8fbf84d60e22009c0550e1a004c3ae4b9bacaa0d9a011d3652cb6010c0118b9a9e6f12d40c78526989b19442d44bf985ce1ac25cdc029005e111c4614b618bda1a3c1b047838ebe1e0a546cfb70aaa42224abc13d04420d1a1b9c37706e60b8c1c4495585be40221e6c5750799254e20d877a92a3069c718491387924d82414c19d23611f5e4ab839112aa23bc59d4761a742312a1aec5af077e16221adc1852361079e07084a70ec22102009c0550026079c3eb838b0d7e1bf43f5871311b2235c46888db24f61f9442887fb10d221ac89787b706b62ba437190e52b3e2bdc56285f30c7615944db87b5151e244c55a8621085e20a41ae887e922722c48ea8adf0d3612c428787ff09aa16bc2d983bf0b122bc2414caf720b228bcb3893b086b70e2c3f584b50dc6567c57b8ac50aca1b54b31835b11691fc62a192968faf1afc37e87d715d21fc4517825f0c464ba446c88d1225e22241b081850d1e471c55a839728264394562863b103f10bc43f47f18fae2ba435f89b70e26236446b927b0ff61ed454783970dc61fac8728af70be659c457885d10b664274978853915691f6e74b83868faf1afc38988d10dda26da2f1c47b0b2d079e02a86bf0026185438888d710d2236443b81e70716178c37186bf0c2a1c44468886b11ae21a43fd88d90fca49ec87287eb0be63fe44da87b5151a0b843d78ae70fae2bbcb3886cd145a545412f82bb03ee0a0a3ebc5bb0ba61ffc55988b115b91ebe0c796628ccf08541c345e38c7a199a0f3c05500261afc30a871111ba1dcc468912f11ae21a43fd88d910ee225c3f2927b0f5e1dfc37687b5072e1fac0f38a290bc628b20f3d0e50c7617cc3f586e310d21afc0f387d70b6e1b549f0851f0b2e1ffc379834904420f84286833f0ace0b8454347d7951a59c457785d10b76174c84e85391565079e43486bf126224b45448ae72ce216dc36a81e715ca1bcc26591ec8f5f1afc30a871111b2225c1cb941321ca1fac4d5863b136a16dc36a851f0b2e15fc11083e1232626ba3bfc25f05762224b0a96348ddb44bc43584b5031e223a333c5b727c20e6433045ad80a2014c2d646598c1a0ab21a7c2230fae1ea20f3c8690c2a1bf42b2863d0b6e1b549f0851f116a1bcca26865f069e0d440f3945329d106be2db87fe8027004c0d78aa28b8301fc11741af802601540d785690e1a17041c494428b830e4c3f582e3276e235c434870d0b823134b1c9631188e4bf42d983490ffe465c61645c187261fac17193b711a221ac46b88690e1a12d4a0991f72c720614b18852708662fe45fa92fd0b660d243ff919717c9121e1a587fc835f004c02a83930ad24d3c13586bf0e26235c46888db0ff621a443587b7090e4d3c3fe81af0dc60ba48fb959f030a4f4c90f834102b230b4b318be4890f0d2c37182e92b3e0ddc0c28486835f4d3c13586e305d2567c1bb818523e217cc24381af1412598c4f441af824e06ba243cb372cc62c721e0c3c909b50b7ea2890208027015430a801305be0d2424383c10b32225c54e91d50d461abc1cb87eb067e088428f8aa0878318541e0859991b21c521e0c48723b60f02288c1ed045d0f061a585110781147e31e85b70daa1662288d1db0a21121e1a586150d7e147c2e0871911b2235c44b887710d219642f184868cb3147c54e45c18c2a1afc2e088d90e211706383927b0dc62a5453f85d32a55147e30a851f0e32170446c45e38c7a16dc36a859723721bcc3ff83e10a1a159c51345c1878215a60ce91f6878321dc1e0863d0b6e46e4514451f8696185438a88d911ae225c434851f0ad20e4c9a787eb12a6254447745698d7e18f42db86d50b2e1bcc3ff83e10a1a0e4c9a78a870acf1b84a68451f8696144654484d387264d3a1e0d4d315cd0b7e009805507821afc16f93e1090f525455043c18c2a1c5435f88d710d24f84a6991f7033a2b9a16fc6150d7e4d444604227a4c60762009c05516c21134009959d044e0d441a7834b0d7e12d430a871111ae21448cc88dd0ee62344435886911b221dc44b87e50dfa244c50f82bb0782149c16f8aa10fd60e2c1d384872c6a17a42f6929b237203ac2e086ed0fb61daa243c08701c6069426943c1857617bc2f384332c6a4a6c8dc80e70b82401a113d59d0026015435f86150e2223743b988d710d24f848d741eb87320e7c7df408f820204a2009cb6100aa5674047881f06a20d3c1a586bf096a185438888d111b2225c43b88d710d20b7c13a844d11ba1dcc4358aa11226193c3f5838b044e004c33086670bce43bc24381ea80271afc25a86150e22234446c889710ee235c43482df12260d441a7834b10a2466422688dd0ee6216c37e85bb0b821bc437684d509ae04041e08aa10c9e1b7c2d785a907c217042dd844d0c2a1bf428886650bc619043ee8e8909de05043d587a50f8a1fcc00983cc8a232a843f5838b090f03ac1d343c180c61de441484870799089e1a8834f06961afc25a86150e22234446c889711ae21a416f8275089a21ac42882bf0cb21ffc0f592970a4210b454d9345152d07ae35f86150e22235c43487ff096a21448cc88d910ee147c28886f309aa135c3458413078e0f0432f85e90c8207ac43c854e83d704043ce87cb0faa04a41028227031a07ac3b2451f8a3e) (ReplayFast.packedGroup 6 0x8c29c862b087a11a41df86bf276e235c42887e911622b8a3dac4b32cd10f4e7168fb108a23eba011c0130eb22ae43da834b00aa004c3ac83d3276e236c3db88d1225e235c42888d90fca0d6418b86bf0e1a008c1c38ff911a615442aa95f115c612cc28784d720fa20247d948d380261d641e98055276e23643f288d1225e236c3db80231ff20d64386838711a61ed41a588d710a20c5c35f916f15c612cc28784d72106155c83f8fb5101303ac181c1a30605008e46987b500aa004c3ac93b711ae214446c927b062e1afc01188090aa20c5c00987591299202600988d300aa1ed43ac93b711ae214446c927b062e1afc8b78ae3004712cc773880900462bd2469c7b500aa004c3ac83d3276e236c3db88d1225e235c434885111b21f9493d83170d7e06147fc880911a6154429588ad15c612cc3ff8ee70b5e3a5c57a48d38692582cb2d8af507ba3b9c1e492f10b661a4425985af0de22bec1b18ae3215a192437285a9071653ac8b447b580261d6455c805500261d641e993b711ae21a43fe88db0f6e234489788d90fca0c5c3da88d31ff2061447d90ef8aa257c27fcc9bb16834164519494dabe22b8a47dd16f15c51ed602a80130eb20f4c9db88d710d21ff446e87730ff6236493d83170e121afc4dd894d12922b8c3da84bf0dd22a4c9d582e115ea4bf49788afb0b5e19242d4927f04560fd4a2082b5058a0e8c040838b06aa465a47bc4b32709234e3fe8ae287a7004c3ac8aa7062e004c3ac80550d7e0f4c315853911625a0c1df871311ae21443f48ae287a7004c3ac88fb10122d0447d88f706920c5c1718ff907a6155441483910c1a09bc13881cb22c214dc0b888c30d36010418e43d380aa1afc009875907a623743b988d710d2214418b916f15c612cc28787ff09ae16bc29988d30bf2180422480c51c4a0e2c91248f780261d6447b831691f7015435f80130eb22d041e988d710d20c5c38687fd15c612fc0ce85370c1a0e441b948f791ee23ec8104ff9833a0c5a5a0c31704d620a23f8c8690ff90f4e97490f314990c5e009875915da015435f83d30e26235c3fd80130eb20c5c4dd87b515250c5e02a83d300261fc43ac83170d7e1c4c468912f10d6236444b87e5096a26ec0c787af0a4e2b2451985ef085a179c32696270bbe12441b386cd07c21a2c5a085af0b8a165c57d4317a83e1afc25a871311ae21448cc88d1225e21ac43485272746598c4a585ef086a10dc5648367062e0b6c16e854f10260052783c1570986046a3f8c0130eb21fc45764ee7a5e20f24a5b4e638dce0cfa3f8c3d300aa004c3ac87f09cab15949d74b418c4e19dc88d858a86bb143c3ff835d09a92776374925a8fe32ae435f871311a221acb4289ba8dd7214435f86fd0ac64bc41e488b50dd613521e9c0130eb22bb41e980130eb22a9a18bc4390c9a18ac28787fd0ffe135426b83490b5e0efc08e944108da0a7414c83168ec31aa435593e287a7015435f870d0fe21c4c468886b16820e241e991b52cc50f4e5a087610fe20ba402a86bf00261d6438988d710d21fec428870b0c56277432684392ca64fec137827107a612449539627032a014cad093a700612f161cf8f6e96831d843f880550d7e004c3ac871311ae2144468886b10d21fec315826b168227741adc35b2cc52d06135870b0c5610e49f193fb14371a8417483912362066493381952365277625a89ed163e049c1a587fd09b6135c18082ff17d20efc28681f70d1622b437a869b0aea16445fb47f18ec20154009862b0eb21afc171871311a221ac4ee964f23621834137827127f60e441e987f122c2464c57143d38722004c3ac916115925894b1385551436072c1e9964494ef1ba496149dd80aa1afc38988d110d6061425a8527085a004c78389dd0c0609c41b6819514ee18ac9fd962709224a9c36680532b42229c88a858508d929de02a86bf0e262344435966300261d6456449dd830a3c1c00980550d7e1c4c468886b2cc61c2c3ac96531591242e02992c109fe046a404c34b15251d86009875900aa1afc386876112162ef45898ee7096a1c4c46b88510ff621a42a089dd024e0c0417f880909b607dc3458389077e1bd431685af0aea16345e2490b8ec2015400987590d7e1c34310871111ae1fec434890b16822cec2a08a0b024e0c0417f880903ee1a44345838926521bd431683bf079216bc2c68c4a939f05d490f490b80aa004c3ac87610e1a242c585834b0a82273c1c28a769217015435f86210e2223444359597030a1d843868ff911a221ac1ad95968ec3004c3ac8ab900261d6457680550c421afc00987590e261c342a08761139e268c1e490ef12162e2c336866914860e1c2b580ad1b4e393404b80c4934723444359597096a235c42888d9107245ca485c3bf07924d945c5476180aa1afc00987590e2623444359597030a12d431088d710d2214446c87e5107249ec386854105c21d8472a838b06ee096c2fd826f04e2031448589a7015a441c9e881f7077e0f24a2f8af492170e2c0c280130eb2015435f89a3121624248c98a6b0a1e1ff426b839b034e38c42ab8e62a3271ba48fa81592582155c2824e558d7e1c4c468886b2b2e28cc4d38185015a0e448d88e5504e203128b9d66b27a143be1df83c917164276313938e8ec318b4135964f06f2404cabc818503ee)))) (q (q (ReplayFast.packedGroup 6 0x439e31280ad21cd5c5e15d9200a473150c91c57158da61cf2133c1ff04ce1f1a466c743119a238ab89c1f306855c461f88492ae1f009c01581a0a8b30ff4a615257897e495a928c23324a11f563d387d528b15c3614e943cae171ac4266852b03414256a789094ae131094021804d01e64922b83d03d1dd21344815570588621894056845908264f4282bc39d20ad5c0e27b8492ae0303dc16856ff8c5619da801d2f10792400ab7ec0132639232e40088cb0ff95bee062962304e20dd2b7cc02500ea04dab7bc64d241d0a060fb8280adeb12e42a191d0ade7585c938929c901b203417f56f1a4da000c3be56ef8c5619e2b76d19d29ce16aa2f2c5e507495a262b59688879b105c1e6548781c2521a067c0e1019d052e033814aa36b189c8da53478db64d1a9ebc6c327ad59c636c9670add718ac8b94a1b8c0e286a978c6c325e1583e175960ea773187c9dc522b86fa48aa297c7570a5d51ee024947aa917522c97e56e995c22be41f38ac6a5474a8c7ea452f8a7614bc397969d0d2a18043a5452f8be617e43a586a30a5d5b9e52593b51621253636f894cadcb11bc2339455087657cc907453d887a18d429e45ed90de21d445a92350bda0d9a970c6cb25c15b8e365931cadc3012c02384eeadbf12d42598c30901318bc4044bc3979a16ec5e156dd95fa2bccb548ab6adb7110c9c856d9877e16bc971523d8eb248f2988c0ff2621480630b9200a46348c438956d794e64ed459d56bf8dca5afab6ad2710e215abe29d84bf2d5e1cda1ecc3b107b15b4e06980faada318fc32f56cf8c8e3bb28dac64923694fe646093f9117d4e6e326939aa4db058c936481f8c42207ab66c6cb0e655b2e381825f0c3221fab64c18519c952d635b94b4ad7b18b4221864d25224a0c24882c3228d4e3eb5e8547271d4e76b5e854727394ed631b93b48e6b14ec39a4745a46a23ac4058771097215143a296c78bce14a2b62c5b7116d5b0e314875b25215b060c7956aad7f0ff42854b1d8c8e2c72b5ec6470a8e1d1296fc5310a661a6c96f53478c8e15243a2429ba68e202a145c28b0536183ab5dc647158d5ae6286856094f7158c1e48a7aa937526c37956b787c2140ab5ac54916c95ace366835d8d720d72b29d653240d0c5e3668316ad63367ca63475f8ebe210425656af8d2a141229ec53d2d3b5a7439756ada32a4a72b51c0212d455aae38b8360ad531ae41e48726ad4f192499847b58d721ed2b52c6150e215a8e0338136ad4309548b2569f85c60c7c08588a69023158c9bb929c877b0fdc1de4471808600f4238401590220052b4ec69b0a5d5a6e8ca91ac8e4f16ec39391ecad33553c09c82f106e145ae1bd916b0bf652e2b4bc70304be3bb62178eeca5e71ae49794fbd833a3ef4a5f56958b6e165a906c6d324195a4e44f912d1c455a46365837b273d5a3e31f8e22ad1b50b40d0538d8e021cf4472938d11c52e6e12f861917355a2e1c58eaead1315b42e88dfe989b1b9c626435d89660d72b0cc0952bc556769608506a5af10bc96b5253a4f61f9497896510b5e58623eec6d70d7212cc28787dd24a50bd62bc82f50de945ee4378520a267135c8bd85208ddf567430091708bd712d409386b905aa063c37785270bde17ac8998366ad0f180c15756838c4e1622b40c62d055959f635792f9088e14dab3dc8d710a2135a3f0d0eb225e1f82b39c5b3107d4cbe9df932f299959c6321859aa48752c411747efa4861c4a377c2d50d7221bc43a877110a21fec91a84d705fe0d9c37785ed0fdd59ae21e9170a6631b5c28784b310b621a427593310ffd59a616a93772711599e46b929cacbf184c43f557f849255fa97cc2eb25f14c061c69300900b0e344025655a10e42443789050aca7180487b4535818a588c04c8534ac8b271c33c5639833a45bab18d6231cd158be39f87deac5318941c6825f2b8d0c5e4048316ac2b010401f831eab8f191c2179126ab3b1b843a955798c961d4a87ac64321e94bae9758740aa571dc4474919ea9a70314b11827123615136324944ca72b1b949ca54c9abaa142296bc83924f6158c30e966725ad47068e0913aa96f3abc95085d2a93f17149df54518a8a4c7aa26c5c52b8e16224d1c3c91345507e2a39296a71b22d48e4938ca7f7193433b46938dfe1a4a459c703221622ca9d8c54526954d562a29355113d4ebe373927ea75718fc30a94c6a74f3b7c3928edca74746dc2cd435f871a1b4c37f834b05aa368c1af880727451a4e6d18693116a48d49d1c8e50fc1368e2f68da2a74316cc97e9305107d4e3ea6488e2a70b073c0e5809b01ad4d66843907509a23bfa9a8c623298d4d16282850309821002994d4d903914c6612482c6a603191ca6352d98dc21d3a961c34b024e419ca888f1ea4c73f6478f81a91cd13efe7df8376a44b0e540ce962e9f5f12cc2878fae91672d8445951b58b8a19da8d7c62b2cad464e0c293a2a2e710e42365115827a44527d7c6b90696049c26b885710aa20044648faea2371c9481c5115869245a2856c69109ad09fe07f815d04fd41f618c957b063d22a6a1688a89ff30efc9b24fafad021bda716c37d26b1222e1a5888a929b193c2d448fb884a0f7a469d413158922768858b611139202602180410b210c5e98c965880ab1ae41e492d90ba5008e25a930080270c5c009875900aa) (q (ReplayFast.packedGroup 6 0x4cec468864721d61d041c58a9915764d3cb13428789b20adc0c897470c3612a2141c28701ca0a0a26cc0230da6064426c874107164d2c15b96670d36475443484ed1287241c56c49058722241a26cc2b72d5a0646b9182b70d961a54482838d279e2394534819115c2143c998940f2e8906463698905071a4f3c472886911c6472442888e7107a5c8c01182b70ac61b2c359869d0d361a540ac8819281e1bcc37b85af0b7a16fc1a48351277e0d0cb5d8051045a250c4a09745158e16a41f083fb17062bac25a8b3f08660b6c16e84850a52122c070819109b12e0e21e913121ed13665c18037007613625c1c7770ec60f1426a4a698d962be4482838d279e239443497230da60adc36586b30d3616cc37987ff10322b82482d7230da61b2c48293cf11ca21a4895839109da2b84483c6b30d3a1a6c9ae49058d962a9434a869d0716499cb9180230da61b34365934f1282241447288e309da472457091971f7a0c24575919323f12416369920d0e7a2bf4b1396ba8ba721ac99b449fa5424bca011d0fd056e1b2c34d8023093e067467285d3120a25bc4b69020920b1b4cb5d873d11ce1bfc2b18ac71052096cb6745d3833a593c48289072041127e87e86cb15aa43f43658ab70d96008c2a083912e9a4d3c87e86d3056e1a5430e83c9093e174c2879451281e313c62986492665174e30e8c2f14d2281489d84312302487224fc1590d9a5ce4a7890b2804743f415b86cd0d961a6c24f97490ba62d545c1802328a214344568b7a8ba71b2c87e849f2e920e3455b86d325d62baa24fd0fd0d964e6456a838d093e110c34d8ce50da61d0428e90fd056e1b3436586950ba60f24baa864d2c02070c84a849094631b2c55b449f893e174e36590fd156d127e369874111ce2394ba4927b0a3a43f415b86cd0d961a541e492f10ba64bcc2d7849f17f62ffc32496a70b522f9ca7895f121721544859449f856e1b4c3a088e724f64bc42df93d70c3a43f437f856305e6191c217969710fe22443e782b70c3a158c473842f10fe096c93d93d700724bc42df85bd25e60f2441c86cd0d961a6434b97531462250c57c862d25ae19249b0860f06120c4c24f83b31e1a1de40b3905aae9343f4b915399a1fa44ae3658aa4a1fb0adc94e90fd22560adcba186d30d2a235c46890eb24521cf4550863b2e925b6c54c9331153544ae369869d0d361a540ce8ce526d6235c46890eb24521cf43a0863b0c8e0e2c5618abb297e4cc455e50fdae9e4e64bab86d30d661a741c890fd267a44ac25c818523f20c248cb8acaae9f2b349ccc6d326962abc369934b0d660adcba7861b23ba4e6446c88d711a20e2c93d90eb25e21cf42d7864709da2b9c56c93bf157d5d5e15b97430c361b4c359975726962a72ba1c6d32e855d5e3699399071a2a623b4c7c50ed15d56473927b11ca174c9798c5318c65b6c3289331187d5d4e472886911ce49ec57e8aeb0b76174c3ff8ab711622b82ba8cac715c24e4c57c574fad5a48a2ba6d2292e9759bc47257498c8e2a5ab39c69b0d2a1402b37c869112a0adc34e86952ce659bc97e44ed8a1e12cc2765743a53a23448759742ae8f18fc569540f8da64834a0794b4ae8b192457e5743871a1d02424c38d10915c862f79720ae8303dca1451ef81ce49d2424c7430e8217a4424495792ae13c2325c64b23dd482e3ac920aae7f193465443c1896a0f02b9cc69b0d2a142ab97c44319ca06fcb0051fd8a8e47f2b65c38d2645523e3b6929ca7631a6c8ea536ba53a0ada577c6db276124e62b196cb12712ac625a948e92775b54978493991b24a722f1c5e30cbd24d6328822d092e124406a936a8573589c2a042b7856e1b3456742b7ae7e235c43497390da65cbc57786cd127624dc15b838b071a2a7c477974315c90adeb9786cd2e8228ac31189b3127224d4b9f88d121d6235c43488d90fca20e4b9c86d315de467c75785e90bce191c5788ac12c4e4cbc5588adb015a59443ff87fd08b20ae415b8351083649d2ba0d73f11ae21a4b9c86d32e5e2bbc36697412e874d2c99a854515822b6c997c6b30d364cbaba0d73f11a244bc87597390d9a2b9436986cd0d361a64ba08a9f269e0e2c8cf8eaf0c8e2bc44368ac0ae830e348cf85e90c8e0d94b648ac0ae7f5cbc3598712ae7b108c12985d8ae732bbca4a9738ae77565c8be91dcae731b3457a5737806e00ec26e55dd87ee142a9f5d2ff23b92bbe3668aef2e522bd29aed19726ba22b2577c6d32e5e1b3457793eb071657729f5c6430d664faaaeec6cd0d365cbc57797392bba2b942a28adb0d9a1a748cb91eb06a60c24921838d153d577634d86cd2e5e5774286850f115a2b6aaeec69b2e72475455891dd11ae21a446c88970d661884387838b0da61a7434a91150dee2bc41a497371582110c326849107c25774b3857378a925cdab9cc6d3269648a457288e30eda47748ea8ab0ae6f465c56d5735871a5cce8cf9731a32a4edaa6fc6d5260e20fa88ac6d50c2a16dca6f44ed8d661a5442d886909da445437b572f8d9a1b2c579572d8c8e151c39e571988665c62b95c7392e53004ca275727822a22fa5a3c6d3168e4832b92c6411591306660c85b3183d306e61285bb18355c8e3658ad480472e0c5b88b8900462d52b90c27b08b55c7e248971d8842100ab8dc34b0d761bd2b8cc647262d) (ReplayFast.packedGroup 6 0x15442d786732db91a5e34d819100460a0c29b860d0a9211d4365882916f61b2c0c8869b23aa14dc306882916aa18042fc8531050e1b4c15b86990d2e2064af881592d52154c2a881c9171a4b3c33c428383221b2c0ce8aa5004615243658ae10da6191c1c6919f11ce49ec0c8869b050e475437f82b70ac61b2c1418a310c3a220421792f127ae21fc2d781f704b62be40c8819b032e1b2c34a97450b521b2cb0789410d89099e0c886cb0d36099c38d881f120a06744918bb3173e2d54b6d838d05062f22491d3b1032124166728537087a2e7a40fc191103e1a6c8ea8904903f0adc0c8869b071a4c8c0c28ce50a6e10f4554471b84ce0a1c36982b705e61acc30e83c9103e1c6c8ee88d911ae234446e927b10722144875912f0ee64bcc97885af1246467c2f485e708a6116c0738935201e0d94b5586911dce136c18183a4926b0adc30e8191050e1a6c0ce867d19ca593c90e8a2292470a1c15b86b3103e1c6c8ee88d924f64bc42d792f304ce064434e838b071a248c80794bf1579248e0c8869b19ca0674807481f87921b4c31f85bb23da4044442927b21d6231c8cf83990de91c6e13381910d961a6c491871b0716207c672819d1549207e4b9897511de2d9238dc2b703220a1c365849f0e362b1c14382b70792064436686cb0d361a54672972f103e0674286850516f5248e14382b70792099c0c886cd0d961a7434d8695071a127c38d894308863394b97881f2c02065c286804d038614144c68c3b126a0d1a40fc44319ca20dc326960103861244a7890970aa2424a38dcc3f17fe5b6c6314267850e0adc287881f071a20b438d82b7050e143c40f838d105a099c0c8869b23aa1b2c4918bcc905b1b4c4164923903e0e3413381910d36475415b86b31e1a2e74b649322903f099c0c8869b050e475436982b70d961acc40f8923033a33945cf8f0d1739248e5aa8f0d16a5207e2878a692d522ffc94f8b8c84cf064434d828700464754259850f09be0adc36586b30cae207c48283c914d2135438d8855071623243fe8349124625cc4ba902104cd248e34d86952e5e45a2482caa90d3633940ce8a94903f064434d828723aa143c15b838d103e29a4991818519ca2aa240fc38d0cae064434d91d50d961c6c5cf844319ca5cbcb0081c303221a6c672819708861b2c4b7896d0d3a1a541a38923126a2f2238dc2870966143c36982b70d6618741e492db09aa16f42df8853109a215493d883921d6211c46493d7233e5b843fe80390bce0d4422d91ef08a5127e24f91e284cf5ad45bd4089907249ec30d8563079210bc40f92f127ae116c0f197210b7e022413344d98b66228a141c2b70b661b4c359869b0d2a13620f4c50f14d106460f4871b056e186c0c882830d661a6c40c869502b2142c1f0890520b61b4c1c694c70c8e2afa82dc69b02b25afc573428383221c6c0f482b7050e12d494e88d710d21b4c359869b20b64cbc1418819296a1bcc2d98af6a0b70adc143929d11a2008c2a3838d0dda26aa141c2b7253a235c4348851050e1b4c359869b265e206445684d50de60efc1e485af0b662acc31596f70aa2486a0c8c02303220a0c82d90958a8e2af282dc19105061c6c15b861b03d21b4c359930117bd3ef61c694c68507008c2a2828294d30f248ee932726b520b6a4e94b483231c6c14380230da60adc0c8850f0a8a20b457494b5291e2302416c64d050e008c25985450a1e1c6c15b861b03d21b4c359869d0d361a54498892f125a24cc1c693230d264a743878185020a235c573885b10d21ffc3fe85af0b7a16fc1a885a924fe0f841f983f9045a08ac277813d02821ea490b80d90102076c0e480d5006204c408d41918e3607a414382b7071a2b640c8929d0bce23444359427031e26ba38dc0230d9620b42a28ae1105a1c6c011854712871b2c56349058da629a238dc1592e720f8434d8819056e1b2c35996bf0da64aac57c85b30e3520b63658aea83d31b2c0f48aeb03d2008c36585470a8a24144169751156d20b60f480230a8e1b2c5638943050e24140f484b5056e1b2c4168af8928707a401185450d962b82482c1e92256008c2a286cb15c2241415b85b30d665314a6f49058d362062416c6b30d364efca6685af0a1a4b6a3c0cad90507152455f41e983d20a0c15b8287253a235c43480230a8a151c3598f0d0c361b4c3668391120a4d3c4d78abd15be268cb138aac85070adc94e88d710d2008c2a285470da61acc34d8a9715364cbc55085b310321bca0f4ca9d0d660adc143861b00461b4c37f856305e61a541c8934f0e26236446b87e510a2216c434966f1286143c2a484b32dc21ffc3fe88b50b7a16fc1a4835122d204f427789b10f6a5cdc26a811f078a15d41f5882d10561e043b581e9050628a2786c61b0b764a745fdc63f0da6236446b88d110ee21a487586610dea0e647574b83a4e24772534c5b3260e228a491d74b23c513b62dd92ec850f13b414382b72e46186c01186d30d664a7446b8869159a1514565932f15a21c3c1c5966e89db0a1c15b97230d3633940c2819d2d962a62143c28715760adcb91861b0da61acc32394c707160e3454c891f124623ba143c023050e2aea26cd41723c60f84472850110d24cb2143c5471599064636996ad233d008e36982b70d9a1acc01181910c3613641439743253a))) (q (ReplayFast.packedGroup 6 0xe4417494bf145124062b6856b143624049d08902987f4be488e4c018972508a5ffc6210d6a16dca6a927897fb1a5434d899097f7433c758847d21852fe67558483217d2f3635a911497974354863847d1d692f263268053009a10e424a4b9f9cc23e0c0d38f169707191cb8a4b7b80ce01ac28d4b5588421242518c6150d6a2fec38a49a3ac1644c4b08499d833a4b7a4cdc633041657824c8c04f00a6142a4c6caa3131a06748b0893f11dd26361c88aa292f70b840118387063525e631c921a92ef0f74a78965712eb56842494921879224824b9c013184925be39c801317b125b606080c70c5a025a4a1c39d20d92076029881c88e318342fd8470927718dc39b429b815a0a6c4444939a0e23be42689082926b0e349e649238d8e4f72490c1271e1524761b48340920b0cfc0e0834291f306a472348df89725932322c6dd0c89224601187090c0a11245fc488d8e12422429b484989661b6c3494829845a355a40fc44501aa126a3a2c38d0a8a1b6c25c818f0a521d1444647178ac6597a22ec39725b10d9e38b836688ab11742ef84548fcf15b42b585d48ed3237c3b486851aa11da68cf867f11bd1c6e2f083608ddb1dc44748875246a2122375c25304310bbe177826f06ed1b2e04b80be8d2f43ac43584b90a8a5b1c71146458c8a4642341c72326de1982325c4b90a8a1b6c99e45bd886656fa2d4c1392a9e4fb2289d0eb234113b604a803082931c240a444eb8d221a2434184dd871a134e6cf96b12bb61c42250c1cb0136073a23fc023008200fc18e43fb804641f21e0c02307810f1e12396328783524c2fe94a28767446c80b4313830a0d9215bc25f0fcd0636275921307d651740a041138c8a044a011c18d2e56008a0c8c04924a1063634a80232e460adc30d87150626236443b818d2e460ecc15b861b0d360a0c56691d5155506361d99723056e063401182f30d2a2a6418985630dfa186c38a88d91242247446d87b710ee49ec21985bb0c8224e414196170cc2197c43f8a25155607dc15a82bf057a0644250825b0c720ab43e480a70eee26b40ea93fe8767008ca098aba86a31a442944313a4162b4a0c6c0230d2a192c5699723056e008c94e88d910ee0e4c2698a251fe61fac568402380460eca082c105031a1da2141c64109d9099e211840083c715e413b8660832308ec13b81e303fd02ae36a94ce811310f429c846880470a0c011801306a2008c04480ab03220c4c359871311ae234443487ff15c61b34359869d0d361a5440c815904ce1bcc37d97390daa0d248cb834307163a2c376920f0c922a821a8c69b00460224055819123aa1b34359869d0d2a1c4c46b88690ffe30c440c81590de61becb9c86d5069231441a186491d16483a189c02313750a1e5c192f083230adc30d808900461acc34d893b03222f2c38a86d511ae21a43ff86f310322ed2055c0ab00462b8c0118aff02b21a6c40c82b70506186c044802305e61acc34a828711b2235c468927b10ee21a489791ed0af21bcc13386fb00760f1c345834922d20e2c11e8aa712960d441b085e9112219843e482bf0eed0a1e9b5828284cf1acc34e869b0d2a20640ac839127661bea055c6cb004602243ff88c10eda4dac5804089856e16ec011808905060c4c5e785b318ca309c2d781e918824efc1338c008113022414183130d660adc011828703220bcc1d9861b0dfa16fc2de85af0ac612d41e491dd03d25cec46c88d711a2268c93d883910a221ac9eb86eb26ea4f441e084d5233244ec08280e7010e05a4055812913261e7c9df878912f602bc23f827b1dd90a1e2df85b30b7a0bcc5e5899d1336308c055c3c9096a186c8ee973b11b2235c4d1927b10722144375937527a20f0426a810501ce05a4966408985060adc2d98023062602245e58c230792314436686b30d3602ac5fe864d106e110c65484912b8a53c400987132156396c46c88d701ce49ec428828681570a0c15b85b300460c4c0448bcb04ce308a044c3b301120c4c0c882830b5e008c15b80ab277e07a461840ab8766022414183130322008c1338bf08113022434a86490b5e16a42d6927f05060c4c0c882b70b5e008c13381e907f64efc1fc899101550fee4bc8be907f602ae116913081130a0c1898191056e0f2430d85bf0b7616f401186b30d36339429b842d04ce47744bb897b13da236446b883910a2116c2298089015649d2189c3b306260adc2d9802309ba192457d44dd8b5e0c4c9078023002512de0098ad68767008c56b414f8d361a5428c814f0a090c4e01182b70b762bfa184c6d7261d0ace079931885071b2c0118b0084cf10bc15b83c9089a186c01186cd0d36004c94e888103d2236446b927b1072214497892f308b6244c2d780e704ce0a1ca7883b307ba0f7c9548282850f0adc9eb803925e216fc2de802300260f2417986b320ea0c24189905d1e223b9c1a886f1096e42c42a98fc9035223e496642838d2a59cc62082b31879099e85b83b307ba0f7c95485588323008ca4a8ab8824b004c8a640898a26049426e402383220a1c01186d30dfe0adc17986b30d36099c323854923aa0a0c30d8fbd253a236446b88d110d243ac8cf838b0112241c55642838046152432382830d2e0e34369919f11ca21a40c8869b0a6214dc30085f923aa0a1c36686cb0d662b8440c95f10de6) (q (ReplayFast.packedGroup 6 0x556ca8381d703aa34cc6b18d351b1a36241ce8413091e064419c8d4c9a67556c1cf839b1a6635c46b7848f082606446a5833986720934a89512399f233ec1cf8cf4a22b3bb46ab94f321fb004c60a4d579e16163c88a88790b1e1a8435690fd053a422419f83911aad447694a8cb09aaf1ab42c790fd10f2355c23f8384a23709248eb50fd9ada21e4356869925f60e22776c56d0ae243f4a768eeca22b36a43388dac9ddb43f46b686a10d5a3bb287ec58f0ada15c43fa90c3218f093411750b3847a090469948798b1e21e466d9529218521e602086a10d5a21e412791d721660cfa43cd0c71e1636a412988791a35431e785858f062229dc2fe86ad0ad617d434c8679002630a48918c1ca18717f42fa8676a17f15b42b784f9080542ce2b6857129da35b492a86a10d5a15ac34c8cdb14ee502c18d8109038a241495f50b194360e1a6abd2550d421ab4161829d23ae355c19f4f0b8b1e16bc2fa85fd0ce615ac785856d002616cc6115093a51e4a726b6c56d0ae253b48d34d578d42181c35685f5055a422416183431aae054c6b650898c0e17d415682c323ad41f650d838498cf319c630507185f634f282dc0d5092d405eb6a85769fe7372c6db845118fd3f467e88df28b1f15ac2b685d10b1d3efe6a38d8104fa322a7aec24d23ad391e35086ab0d5a1a9c34c81bb036e4b126cfc56b0ade57ca6c3c0131851099e2b6856f04cd163e2c78d871b3e5a226c3c58f1c8e15b47ae8d871f7e35f40098ff1857629927dfce4705913d762b58f0b80263072776c1bb067d3ad632e8d809cab30345ee85431829391e032858f0eba37fc6cfc56b0ada2bd46c3c5b115f535b60e292be9aaf1a84356856d0ae208bc4824d1baade346253bc56b0ae20a5c127821890f3475c3fac6a10d5a1fd23e2cd2b2ace34522c7c8790f8a15ac62f856d0b1e319243cc56b0ada17423fac33f03760d0a3e2c013184d1b16302856b0bea15bc2dec46f07b9166e08895728b1f16cc6ff448f9b0e35b41cf8d1a85df4eec613414f8046053c1ab41dfa5720e448ff824b02b21ba41749267002e077c0c182ef03320654247924302fe0d5403e8a1b297e1c2c456814f2836140c2608a7703da163c41d855b0e46355c1c442ef872247fc0bd8183002e4ae412586e905d2499c0ac837705de3c1c138848e8b1f100424681ce891f1ba411686c52b39077e00b92b9072247fc12586e905d2499c1ab9691091e077c23c92d9160111e60098ad483bf1ba41c882e9257208848ff824b06ae005c9338a1b00464d5c9cf8a7723620664960822d091e163c182934f069205640ef9493245e482c31d9515274a1c5446c88d7112e21a423c83e10a06143435a93a888f31b542cd41df8722056417494bf257247fc12583570dd2499c00b8023273e0c1c50d8a772362123c9ab8199258208b42c781df030a130c258934f0692137c1ac89a70fea234443588d710d20bcc23c8013182a1ad436a92fd2ad61bd460e9641175d11e63fa88db0f6e234443587c50b7a3c840d58f1708f2075443c887d8f4e05123e2cf551eba1f147a647f5a76e221c53247c591a221ac23c87f510f911e62a7854d08f2149a2dec6fd01fe057445587ab0f4a1f143cd812d276e1afc72a88d68b1f2bec568801325b1123e95c8017072247fc12583570046286c374935705d2499c53b91b103324b0411681850e164d3cb488349044252fc0ac87390b1e391c35a848f0da64ba446c88d7112e21a437b850d1d6a2b44573973b0b7a140c5598ac31b3e4f8c76fc75d0ac13ad6b5b96709c8f4ae400b802314361ba49ab82e90722499c53b91b103324b0411681852d2247fc1a48221297e2be43858ad515d61ae4b1b85bd2b2e2bf456393e3156d163e0ac83910dd20ba493392b9044247fc125801706ae5a449a78a1b00464e7c9ab8a7723620664960822d1c8e073c3b888e911b621c444b84c1060a52fc75a9671107e48a41f085af0a06145c04095a301a6163c76f8ac70a8e2baa76fc887253a28aa75ad2b9002e008c50d86e926ae0ba41c8926714ee46c40cc92c1045a4d3cb488af9110e123a723c77111b621c444b81dd0102145c28183e12ce228b457c93d915a1367e1f0871311b2225cb3881dd01020fc457385bd1585355e2aa8541039e18e4246957f29b20ab26a8c7a90289318e1c4918a98b72ca46118a65184e316c60e4a63824e07f476f4a5fa06e3fc413e8e6085df0bbc1174a5d9f7e0dc2481c02f045a1002480c5f329c5006e6458ccf035234b200bc39123fe005c00d92b9049608bc3f582e900de0d5c9a7891f004658541bd8185297e123c4a4892f1282188cb9d91cd122a4e4c48c401780364ae41c891ff04960ba40ac8377045e183400b458b857624fa00bc06d002e07449c880d6891f0e448ff83492572088424793f70bfa286ca4989011211123e247839123fe0d2495c82210b161ba453287eb2416511c52f8a6114c61ad4b1b458b8722004c96c8a32891f23f448186d30d5612c41c891ff06924ae411086e905d2499c0ac870b14ee46c40c28199258208b40f6848f2e5a28945118a2d0d724e84b1b8a2b145e189c9f1864d0b22162c523c42700bd123e47388e3112e47246318a5f2ad64e8441f8a4714ba16bc2474c6391ca21a447388970da61ae437b850d0a060f84b388a2c9207) (ReplayFast.packedGroup 6 0x36240028d6f223a3582003cdbd1a3900160038005002231f40d4911d1a3900461198d8900221fd41594011800e00146d88d58800f08cc6c4811d048208f46b78cdb1a7100166dc82331b12059c0028cdd01fe004463e80af0252001c0768d6d1add02be1198d890ad615c417982fb1a72366c151821c8023001466e80ff1b7208cc6c481670ad6039c003812905e60beca9e8d38800f03fc0238db9046636240b380370ada15bc3cc879f0f46485c204840d1b6e583420140059b7208cc6c48167023a00dc356856d0d32013c83e80050f3e1e240038c9b008a1ddc3e480af1a720c7417d9595025233fc07e801103fe080c2768c7d04fa35bc4e18f0b211113b62b8856f007a13b2057cdb90f1200dc83e82331b12059c0038c9b008a1ddc92e80050f3e013c08e85fd0ad617d42b8856f0082336c6b78d5305e604a407e800b020200c467f809518fa02bc13a86eb1b8a19dc32e89b69aa708cc08e8cdb1ade01146c48167006e15ac2b89529043a371413a951e800f36e43c480050f3e41f402782331b12059c01b856b0ae244ac6b780071a7201042cd8cff020204a417983212a5208746cd8d531b8a09d415190b118fa49748914007800a1e7c8958d6f1b721e2483e804f046636240b3803705f656540948cff000e00442cd8777007a1f2463e827d03fd44ae1198d89023a336c69c9595037e33fa3c4c0e101d6326c0dc8d1c800b464400242b3a236354a002cdb920fa08cc6c48167006e485c0248d53000a01fc8eb4005806e36e483e82331b12059c90b80451936012c6db80050f1220c42b6856f080211d425684a7089a0acc05795c518f90ace0228c9b0092354c13a82bb056635ba83ec4090832103483e8dbaa247021c07280ae9b635c346cd4c5782fe487a119c037229a354c0249191046635bc11a911d1a3a05941ce8db11b72448c895877b0f2218142fa82c104ea315c6e38d9b18fa568464d957d19fe588c1b484690e4a0e1a88ecdbf1b7b15546e34c578ad615c413a827d18ae34e2119c2331a3a03e412a85fd0bea0b3c6df8555223a19ca119d1a718fa45346a99191009244ac01b81651b7a06a469c82332a2d469e12a80f71b360a741635193835207628c8cdb901da03840738d6f193631f405f8d9aa29b092c8eb512b881244aa6b3c4090d421ab4353856d0d3236ec20795311acd44ae2b5856d2b5a34fa891c56b0ada195c32e85d11b8944766e086a10bfa1814355856b0ada56b46dc8423085236dc24885011b76138423d8abca22b137c2b6856f09ca13a46dd971d1b6d42c602482390eed1fd611083490fe942262d98dc4a0fb42fc6db4cdb8d5a1a6453b831b19b53c2e2b5856d19fa371a776c29d059102fe04980be9b7b29dc6cd4d67a58e36da6b0c39f1a39357e01f85710ade026c08580309aaf19749e44d338ad615bc34c931d07b931e663c8d1e995f32bc20e841b1bad32be6de8dea98f3344c2ca8d2a972337fc6b085951ba92716a908cb090f30c1ca88458f9bfe371c2ba8d4687a306540cc91b2867310a41c141e18b1e07841e885f50d321d6c2b7856b29520f7419c8065018e1cc42fe867304ae0e0c21488791bda24760b88d6c8ceb44740d481a5195d0f463ad85fd0bea19e21c1c2570fcd0ce62b581e10b1e01e42b680770baa17d44e241e183c2361c19c8f0b1bfd0ce60f083390b1e15ac2b682590baa0e0c21483d119fa19d46a58c288ceb37b46d643d18bfa17d46c3867883c30ce42c78f0b03c20d242b5856d0cea09646f68d5f0bfa17d41e886788ceb17f42fa867504aa19da33acded1b510e0e2b5856d04b22e420f0c3831aae078419c83490b1e19d407b8909853a081a33ac5fd0bea0f4433a438383c200f450d833903c20d242c785fd0bea0e0c1e892450cf10f462b5856d002624721c1c33903c23c2c2c783490bfa1ab42b585f50ada15c434c9543063e07dca058679002630746998c2283c30ce4303856b0bea15b42b8890907060d4c0f0830b04320c141578d6707a231e26b3c33912120e0c0f083051aaf3c2c6d44c798ad615b42ea8cfd085221e20f0c33912120e0c1a98f0b0ad615b40f08d571bda36a42ea84270c0a17d4236856b0ada34dc63c8d9b1b3a1144526827d1ace357e67e8dac9aaf078448483830d5a1a649444b91884e175248ecc1d1846247494e48798c0a17d42368de31916371c6a5887883c30ce4484838306a63c2c302856b0bea15b40f085d5084e11b45c84d4baa46333a5c8cb0115ea2ae41438ad683c3163c4848383211209d41798f0b1a8a357c698940d03c2514c3e3438386723c2c30385f529ea550c94383831b51242619c83490ad615b44848af50c3e2c045c88afa92130ce430385f514360104037890905620ab41bc921e9a67522cb0b4b918e2a247697f92fc90f311445d7448f98de345413e8d108673181c35685f510f23bb46ab8d1b06720ab41c4838708fe286a19cceed1aae21e468d803d091e247419c8275216124767768d571a3600f4179907c891f00f492a86a10d5a15c42b7869926fe025418e8031070a044448e43399dda355c89194ff06721ab434c86a10d56223219cc03d10f23bb46ab8d1b0d5a1a6419c831d20f90ce62b5856f023a549488a89bb014e00f47768d5710f23c2c2b5818f067206c43dc88dd14362e4494e8b8a8673)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15de638918f18ed141e002856b0ade17d428386050b79141e008850701d6376a283c5770a0e37ca33ac9ef13ea0f9c4ef4507986615ac00286ab29e21a846e78a011a0e080c283867513fd28062b5800517c653c46e7804b198e00dc6f38ddb186600444138c3928e2512ca3a82391b220cbc6ad49ff8ad615b450085b313fd30e667486752b0930ce0028be32a3a01e42b594f10aee00446f98c331a0e068c6634c338d561a8410185830a0e31e4a9982751bb6209c65785fd0ad617d42b68df5198e00dc0938da505465c346a086772a5e3f440c88349186630e49d0801297c72f8c09d8cff060e369267fc5772a5e37ca5f1cbe30009338620c84a7249e1452658c16d02be339a63ec04b0092355263cc6751b9d29e60b6816b1b1d1f2611891d71a611f16075956c816734346f08cef2cfe37acabb8dd28023001463e80b30aee00443e287c88f9734143e58d0c8f931a842fe81bd0ea61f248618a75a2364d9a3e5c6f119f51f26302856b0bea15bc3ae80652b4216f23e2c0b30aaa31f2008c01118fa02cc2aa8ca08aef367c002448f820649b2059c011000a15ac2b78c952be634ac6708d11047e00e402680431a42106c3e295031a4629d468a857701da02cc3e5958919a604248d98093091e0cbc68987c9281902ce1198cf50f0e34942b5856f2a4a0f74637844d010e02ca53ac56f1a4229d40738c6f0ad654946924a7599c2446c3e28d13009234ac690841b1a2208fc01c8a750ef21f646898d2b047e15aca788c791ae929d6a818d2302c6558a3e2cd2b1a42106c6588cff18de039c3e28a7502ce05a468b97091a4529d66708d112236344c0248d2b047e00e4021856b0ade1ddc92e8a7519ea3474afb4a75a236344c02685710ade026c2cd803119a603f4a3d47c599fe34ac67085fd0c0e15ac2fa856d0f8a19dc24782ad14ea16cc53c4d1d889a0f72684d11b0d421ab41a34cffab8a118c6924ce19a56338468b95030de2348a670d4f5060a346263ecc7d1a59326e12c916498fb001464d95030d4217f430286ab0ad653c428084911baa378c6f78dfb08f631f264dd5030ab12e462b8856f009a024c01886ab0d5a06e40da811a870717f42b585f50ada17441c186788b6317f42fa8c9a802300142b685b10021279e6f0847d1ba51b160ae9310892b2e444c3401180221b142b5856f000a57cc06485fd0c0a32f424a8dd30ad615b44f34c9b8ce654d24f3c9e70b662792430c40f28d51b161f08011019217f430284950d8a00142b5856f2be615b44f3856b13ca16cc69546c58c0a0f842fe80c9092a004400286c510c2540c6f883e10d421aac6f3850109c22782430c0f50d4217f430286ab2a06218423180c700ca27ac2aa85370a021d2c4f189e118020782362c011000a0f8430285fd0192125435086ab0ad615bc1ee950313be113428089e10a1e502464146759bce139c67441ff8966136a008c00503fe004433a955d1a4919d62b5856f18de19d4a818d191a4621e4af985779a2e1bc4695401183fe032400285fd0c0a00443629503197a12546708c9b02e216d4042857699bb37fc75a8de29937001406486c5197a326c67086050bfa125466e80052a0634240d38c83190233fc6434d09800a540c6608ccb198633fe23e8c7c99c332f4a8186a10d56140266ecc7f034e32fa65ec56b29e1326e00286c51a060324680847d1a02181400285fd092a540c68286a10d5614046848c7d89c215da008c0c9000a17f4302856d0022125c8bb401183fe00425f1c07d2a3900460028be30ad615bc63e95032a4a341c64d844d0021326e65e8dcb1b9a326c87d9486997b376c3f687951042521c6f34c9b81c2377a63ec56b0ade54946f84be38ada16c623a9177010907fe0ff85b117c6080c00285fd0c0a032424b886118fa15b400291772a0616d263eccc71be2376c67488ab0f521e4c0674be3800a1b1406480050bfa18142b6849722ee2f8c042c0851bba11f46e84be3800a540c2b691770d561a8428081b30b6a15da5f0c6bd0c36405a2bbc0050aaa34cc2bb45b5a9de16d427084e519c116d66e684e919cd15de2b5856d17c22f8c5f3861b0d7a1c4446c927b0b6615da2d8c1ff008a032400286a10bfa1814355856b0ada34a46588037092e34848bb80e10902347c8ab8d252a06348c280816909c22f845f185611a321c945f3861b0d7a4a7446c927b0aee16c42da927490c315ac2b7809508c64db4af24203809e044427641ff800a02be085951d00fa04d2042c4810906372a008c56f000a15ac1ee4007884242fa002cdbf000e001465e820319fe56e400881711acd00466dc8005197a080c67f95b903fe371c0578005197a08cc64d8dc1090217f430284971b76042c00881d30d421aac2b5856d027a14145f0897117c6073c430937f0716145463e8013093e0212430c8610f460512101c005197a05c46e08d1d1b76061435686990d421aac44681ff19ba445408182030f5220c46e38db9083203ac93680130e72366c39285410eba113432b84ae83ff00140ff8cbc9a3b15446e349c38d421aac02780530a0d1fd6026938a8f930bcc8884789804a51ca159d54b228508ce0268d5e8407040c88a814283ff057c057c17119b900466e08005197a00fc2fe86050ada15bc26f911509c233746db804f080e416c8d940058466) (q (ReplayFast.packedGroup 6 0x2b43ae8e3e990f1b4c4868915123e477446b8869190643c42878c76990724547b0859b123e477446890eb1d5d31fe09387b48b37247c49f8c7f1ec21afc3698c8105c211fc2cd834911fa188c97493510e1e235c323893d10d2246437a87fd0b5e4efc4934c8192220d7c486459b8da63d8435f803f007a0104021961312220d7c2758693121a0b4c23f9365069223c449b83a52646075c181859b034a16bc70a8e0c98ff0ba4640847f069231fa640c90d069631fe64089192e6231fa640c03d00865bac48a91dd11ae21a43fe8c7698ff46b463bc017124d18c602080430c621642639c63f0cc131c631f91b898df189490e4c6d824e4e9a635c431262d30e602392e49867189c2c84be78ac649924a8ced312a23d8a13ec03f007a0104709827d1db92e4631c82ac9687383c76781a51d8929d6170847e94274bfc37d4a018d864b6a430c4010a1520269f587fe82931ba401182e1029117063648808879b008c1709614840315d410083cc87b3107c1ec409f81ae00a4013809d013e458c2e084008feb03843c247c7a7ea008c18647c580f601fc09d813500462d0a3c3c7050e160e12265c28f26990fb636596ee846714342ac4057815e015c6698233000a0efc30285f519c6038464895c508d21554678434f9aee037c6504057869e08cc06c805709961f141f68787040d1f1601e8b908f0f0d3c1198057099605fc356856b0ae21a641f6940b053a0c7c90f45bd800a0efc6a544cb9ada015c1a78233007a2e441f64057869e08cc06c8005077e17f430286ad0ad617d42b6869900ae51cc01280c1228611a4aa284cb06320a742aa85532dde141e2e88a12899708cc1a7805728e6036401291432a8a1a84356820f29f1015e1a79553069e015ca3943edaad232640708d7080af463c1a4834f046600f402b805b01b200141df86a10bfa181435586070bea15b42b8856f0042009407e80c1228611a40328879117622842aa92050aa60fb424b850503a21d2c203838b03c210ac2da85af02861ea4417850724da132c369859b17ce4e3c617459b8da61afc9fc86f48a0f00146e685071bad0fb606c82330c0e463c01288791176446c1f64507818637a21f6d367069f08cc05786ab0d5a15ac2b883ed19ea040c1a743ed815e348405780e101da325468a81c31a110d3e69080e101da325468a83152b42502c08d8275069e02bc688911b1a26015c179940d28de1f1a1a7d5111ad90c5601e85710ade1fd2119c23301ca036c07380af1a42327453a8d70846702bc6378c8101c203b46358a7518e902beaa880af01d61f1405f8d9c83030eb41f440b3869e0502057c0e901d635c2008c40d242d00160029503000a15ac2b795f3000a141c2b5856f2a4a004202ec56b0ae235cca058d308023060418a8239015e08cc008805d030208c48eb405d80ba0164118856b0ae232cc6398d31035253d410c82f304ea02ca18ac18104661f24a7a83051b5102cea188314815f060411980050a0e00442b5856f2a4a463c0bd94f11a6250bc19783ed0b36322405780b28b37463c698832f00b208fc63885bd19aa33dc0d2958487db37ac11f8d3c830308cc0028507195e00442b5856f0302375c2cd952502f6320ca178d0507da05c4673459b830228046e68011000a141c6eb80eb1bd615ac2b78827198600dca2587bf07ba118c2cd8c828aef1ddc92e8be2830300142b5856f1a3a0014283801110c2141c0028caf04661e1c500818114f200440b6834918da31dc2bb8c390eee018c92e882117c630cc65f95551a0130ce63f817b2a3a30cca17807900fe12bc32b865d059e33e263fccc108f6332a61cca79002205b41a4857700c6208461c4c77aaba0012636c507000a32bc1198a0114f200440b6856b0ade00dc031877b10421efc2cd95251873320463f95b3190d166e8c98010830329e4008816d06920014021856b0ade54741ee806b00fa118caa885770eee018c92e8821094e372c6408be31866340c0d480b10302450464e84e70b36338a5f1c1a52ba115de01b8039006a15dc6364a7998fa0cbca9b41fb834607ea430c0d90f8a554404995e48f0f00142b594f100223784075816d195e374c0258787191200d405795168f0f0014aae850684670014283856b0ade1e1c11988612a4a32220fdc10103f5218600285070f0e08cc2b5856f07ba118c64186f118ed1e1e303856b0bea15b42b882310f0e090c122823f0472358c69a8d4d043229dc7e347879b2a090411e8d7d1a8a247466d4233802229e465782331bd637840578d950022038c01a80050ad615bca8e83dd29e201e403f844d1ba6012c4309129108a541c13a84af0cae0b42057c011000a06a40d28ccd015e3432119c011000a08cc3c381a9034a32dc0578cfa8f0f00141198d8d0022038c01a8a79195e32f46c5804b289621142b5856f2a3a0f7403c807f089a44a425782750576195c1688d6284670044071803514f200142b5856f17c61bc4661951d07ba53c403e844d1b9a50bca258d050f0e06941194c33998250bc6814be3802229e40028caf197a1bc46e68245002206a40718035000a012ca258787006a1ddc3cd856b0ae215bca8e83dd00fe11340589129001609d4094821920e1280665e800493ff09643e84233816206040438c9f046634122ded18f1a6234ec273832f19a9) (ReplayFast.packedGroup 6 0x5c8f24c75802e470a636c0172365230e00b88c297ff005c8a54be3802e451a018c0170061020600b8080973738f48198451204d2ac61b483848897028c22549138c9e08ba3e2c7c500f601fc09a813b005a084c1ed401180960042100c23f0401064601c81908c3b187448942838c260a0a408c6bf15611af635e8810878f008c1e34a7baa1a001253ac6a904f901ce24e80728feb01143fa47e98d721fa24ebc4392a5923f630e90028afb18742be440b8d6e23f20c0c40b03010ef626083bc909f14fc42749838c7e5c924c0c2ed1e0d0c660118318863f008c18f431b80460c6a367c0230d9d2526361925292831a8c945493f82ca275a49ec6c314f524de3818b9a925f1adc77349278046587a48fc62b2dc9204637e88108e4f008cb4f47018d6e1c9a2f5c7010bd52466313944c91171aec44549158c3244fa366c6cd2cb10b7e384922c83d707ac16f49118da657f2486c7092c0923f636995fe91e300ec98448eda50a0012453c023114d1fe630b913c8f8f005c214825724b1089e11395a88f07008cac84777853250f2008c0eb00210f3622883cc8ed3057407f84e907d2519a38dc2d524611c5e3b6910b05aa1c6c9c444dd8db61372386c6e50b591bd67188fcf08a23f122c9d1d5238e10f44589325247e10848a984670ab618e42c942a5854a0a44246431d80460c72318c00518f611446d94611802e4be48f545c189d256122bbc0350aed0fa63c9882f019a003c1f4458b882600ec075816b0eed0eae22683ab07ad14be07180eb1cc1121603c80770bad11fe19e93ad068111c68e395c4879b038c5f143798826106c851427d82fa1f1a13dc549281d01ce2178641090901c677f81a91ca501be014802d034101b60368fc107323eaa036c39f20ad010e0b1816120c5010631c826d01760ab201fc163028500f682189c71cd100ce40592350ee2237429385df0e29007635f926b284d00662f986030561005e386827d0a5e0b8423f8349003a005c49b9093253a23743b983a501d2235c43492fd127a236493d86b511da0f34019807100e624fc2ec82bd0b7647b42e0966d0dea1bec0098329065e1b5c0b684152de23d2a00bc27d003a005c488852f0082010ca2f93650c22189c2c5847100321c5200ec3cd0a5e0104021801d126e48bca2f401d84fa14bc170847f06920f341c5929d11ae21a497e87eb1279006629788d111ba44bc3b9836107460b4c1a4847e802f00cc4a4806f00da01c4039951b002e14bc17192250dc653043fc863104f5005e00b852f05c6489431886e3004600fc020912106f24a0401e8019003a31d426493568c630e4c29786e3004600fc020912106f255e42c5427b8a5e008c01f804122420de494082e308fe0d2413e86fd127e246447e892f0c8210cc0568915110e18c446c88dd126e1dcc38b83a904f606a476b427d84fa2502297c783122a14bc2d78c890e1a24fc2dd89368a5f1c343c1852f121a09f44a0893f12322454360864125ea23f464383850ed11e0e2978919079a5254386893f093a190449e827d17fe25023aac60d08d91c3601995d912911b7e25c85268cc31b8c1c9927c8b17162c47e45c1a47659b41948a748b371cbc31b83808a5f504c1e6447184be23f21e6c03312910b2e01194a284fb09f42e0893684fb166c2e0806f00da00fc03880732a360f342ec852f122a14fcb718471123e243416588fd024e09f4772452f879a24fc01989490a5e24bc48f85bb0c2600fc021947720060f240d38f0e879b00cc4a4852f125e1adc1e6923d122a247c4938755096a143c36f92db0b6624f2238c63700da00f402080710a7e11c464145f18e0217c22cdc0330eae004c4c1452d8c9a480a1e6c53f25310aa60d38f6c824314b40d040338066250409083cd06fe23f415482752502166c01989410c8e5b0c48c459b82421b4c170847f069200cc4a0837b1222097c1548f6100da01cc038806f2a3648649e583a5125e074c3ad858d8a76157a154c121006625042e08937127e0aa447e858d06f624441c6858b290916361e68120855301b4038837f059e0aa2090c58d127e24340198941007e166c48f875b02423bfa2cdc90d00662504037806d00e201cc2cd88fd2a36247c2e0893703fa00fc0208c6c8b3700cc4a0837d1902247a2c6c91f0cae243401989410b8224dc036804100e20b3c2c688fd03fa0aec7f58fe50e4a3f9a2c6c06d00e2195c1678033128201048de8c808067166c32b863f18ee26042c68c87123e3264019890c8243049c478403391fa443c46c88770fca49ec476806d0cae01c416586150e1a00fc01e803300820aec97a929b0cc216bc130825d191224dc0fe91031db238d476b83c52ba604843c14c998cae321c47e80230c6224dc2dd92f49913010402191a28ed318e401e804100865984236458d8ed231dc4c0859b0c2a18fc0208043123e23f431c8c99126e18c49b2858d121a16bc3699449298e235c1c588691911326663b89811e1a166a3b4c59b0c2a18fc488825f1ec21da2644c9070ffe249a330c0410086198495d85af234624da4c0c6b30d7e1af43188980990f01b401e804100e218e41358c83859e0ab263bcc830b36245448f91dd11a243ac64391a10db631da643c59b122a320c32b870d0e7201bc036803d00e201cc1c58c87269e0b3c47e951b0576))) (q (ReplayFast.packedGroup 6 0x4e1237cc6f91f5b1b8c1cb85572b3e329a7d4c07900ea146a2ebc4290bae3e3603d851a8df31b8c37c4f598026305a37cc5510aae1d5c32b94a10be6180c3a4864f1ec20ab47ac8ec703060c1437c4f61aa9a4f4c28d4f29884a0ed4ad14f0f8e0e1d4c307843d1f19244e1ce9052853f07b4489428d853e0a32786cf0d1e1e3f8c11f900a9d8f38940f58f6120bd38967948fce9c27389476381a51c25329ea6c81cc93cf279c6534efda2a222a2728ce5103523bf2760cee3073e3baa6cdc2571b35387e70f81a91d813e8e1cf8e409e0f3c1c7d8430f817602f41874ef38cba3bca7c6c4cd06d25a32779cef3209d37166e28fb09e9f17e49b94e8f8be65a1a5dfc5bb0b6e2efa715ce8f1c551016210840485230a449b442fb85f6064275dcf4f1d753b9e383966d129a3b9c8b146fb8c7211ba37cc38506ae09ac8f882511f1919fe37c867f0df53e5e0d48e089f270b8418e4f8d8be60ab27b1c2bb143919662fc865888ff0e5c23f4ecd9f463b348254f6192aa19747a74f5988524852717c037007600d47084325864a475c3584e079c0e38ba766c39b20d538ae7158eb902c23b327a7c39d073e4152786cf0f1e19381e0748e069c5f381c07680e51c5d383601b8039006a38321bcc40d06f13cc67a78f590aea3cc223fc6e308fd3d2ea0994d89e5703ac023815f0f0a44e2794cf9b0cba3f5a73ac0471ce93c2e32e92d11e153c1e783904a8807124c22084029bb303a46ec4e659cca3762747c1651d1d39960768e649e1f090c11d82411ce63fb2786cf0d1ce708c47398dee9e1b08f41228fe89e173e4c32e8fa89e0f0e7c80a4ef3a5a24072773c3b707fd3b7601c8575082e543a73ac049008a39d276cc05104920202741c16702d2419206dc0e701b63aaa71dc0e701d638ca715c16702ca05747944d819b0636043584d9b809a366a1e6cf6d1c7e0f3481547ed9d261fb48184e079c0e038c0758e3a9c0f38ac0738f9681bb037470380e701c2380a703ce2f01b63a0a06ec0e301d603747034ebba0160e6c8114e8f82d6057c75d4e81809a03bc0404dd99d0237647474ed7849e095418e4cbb8c2a1ad465d4ec5857628a275fc2bb14453ad60b08ec29d4f1ad468b482582ca2092732c0df1d05391e15d8a2a9c6f014c20f80809c6b040ca82478f81be0394701412f82ca1e3c097482582d20574795479b82be05b475f458b8f36162a3cfc62b243507ee31b95e3055900260b2946503f61e7c0048825079538c63d195489aa31e146a84e1597fe47aa6fdc5f50c0a11b26f7cdef1bf6090c11a8ffe9bf737bc7fb8239201537be11b824504823fea4a9c24512a50fbe273943f28ba0fba6f4c6c90c5e52349714de1893a36fa509c6b50696284c38a4b4390062d0a6eec1a50346385a3b4c4830ed13756206847b0ed137468698e6908a242da6e6cbcb090211ec75342a9855238fa6e3c25717c537161cf904a9b7b36f49f34dc1857628926dfc45311cd36f61f9822d010216ac12c833e88a7185c43b883908a65b6432f4dbb804615b437394368b0b0df48d54001808e457406680010ed5109e2319428851707b49698051084e16148af828b18ea56c26dcc6fd2cd1137616a86c109b936de011935e916f529432e88b69b6730dc89b8bb49b6314ec96f4d9f8a8a44ea6cec5f50e5d366e07980809b2b12840d04b1d8c7e2c726c7ce651f0e069c78d4d8d809e014419e4937a2c207440e580f10101196e056861904be10c4b42818f10e221d441c87e5246a1164b28865b126d362e028824d01013626320863d158535f636186c7167935d62a2854713c122464488fac9ae7393c77d81a91f6d35c67b68f830cba3e326b7c03b007200d471b4d67831e5a4a6b0d5b52b6e06822f8c25f0c4a17c2433c02305c60dec43348f98db64d52448c8f91de5174e2e9884c888f111c4484d5f87f6008c03d8251061a0c6a6acc75b29b90bc6178819506e1113e31f825f05760e3439f8d39224e229422748498d8e0b54424425384a6096418e4d558b8a5a0a6a9c38d233e44349ea4d4d8c8618fc57b4217860a085a431c26910c5351615d8ab48fab248c093938281670b8418c400d846a1f543c880cb001600340594d3d831e22221b1c69106c534e612f863f057658bcb1a43d987b2566c47d85008da31b44b314d338026308268fc397288d3476a4a944f0e72004c5684d178862536c93c4d1380262f6a288c2470a21344638286490c52183a684c4a119e9341688f95ca8b9708ac2e593ae903f1b9c32885ad23c20ff40ac822d103e320c28548d5818a031c01293c08d0b0e348cf88e322161db4389868511a9340e31293d088af00d401d842f0c2e127422b4d0183b6077404048b7916e46dc8d64115822a213265ec71522fa5bd21e8c6390e1210f429c94111979005e00b83d099ff005c7234891802e224240ec017103930fe00b8c3e9347005c4d14cfb802e4e6a67cc0172c9133de00b96bc99eb005c97c4cf1802e44c266fc0172729336e00b967c9217005c4854cd5802e4812661c0172041286e00b8a1a997f005cb1e4cbd802e5242477c01711dd32de00b960685cf005c1734cb3802e49224d0c017134132be00b94f6993b005ca7d4c99802e5222644c01719bd321e00b941a9907005c9604c81802e4b1263dc017257d228600b88a098ef) (q (ReplayFast.packedGroup 6 0x3c2472b81a71efd0aa61548ee89d8743dc87c844901ad089e046822685f73b0c79f8f511e663cd420982fa9ff706a47224f0f9e1e3ba27fbc1df07013fb60d38d709fd356842c181d09fc722ac1f487a89e2708fc1228def06423f8a788ce5b03523c4272ecf13035239727f3c1032a753f9667a8340844f03ac1134cff837a33fa7f0c249059d049639c81248243028c0904fdd8c9a54b2227c617089d164e29c8592813b02748aa447382ba11ca7a5c0f51e951e6e0b2879a9a2315b46884a758c9a4b7210bc251042d25063518a74877b11041de418d8d22063238dc6c10e351a0e3648682921700ac48545778d5e2502071c0e30aed33de95a8cf69fb306946424fd781020b9c129422984520d0a7eac37f2b41367634c8d9c9fa305c40e44fc58e2a1afcb3d4f1fa6825754285405f884a017a139c26904e534161b48f608f1f39a478f8eb30f1e3d6a005c0cd0016050a3c7cd05115501b6036878f204939ce382837d1ce53c36249928d1de718142fe84969ce73bcc0d0436b9ce63c3200bc70b06d6005c3584f8f800654ea785cf9f1d0e037c7854ee7a1763b9c8154f2d8c1a07d463b4d75a61a109477288fa940f0e3454a49fd9e5a3a140068f8e93c7281c6ba89e30a9227f2503ca071416150c4f64fc18ade15b430285fd2e3d25e6ae289792b41398e67a8e629f730aec5134f2381f63c8a7dbcef91f6a068c7bc4f1b9f0e3c6c0d18fd484e75c4c1394fad9f5a3f3a222c44501493eb678a81a91cbd3e76309861914553e5e01381f311753e467ec8e69034a3e227b2d44925fe43c27a5d54128e5373621491750ba12fe67a590bc8df71bec7cf4bcb9b9a2fe45e54f61870e0e14151831c8b23082c2c84f5f81c237527acc0e101da3a4a78ed429039127c64f88fd69d930394073903680e301c47dd4e279e3a194a6eecf651bba389c764459b8b360e127aad07508a2394a714ce2103523b0a70cc23d046e3f82701ce031c3200347144f4f82ca057c7614f4b89063aa2791d527010104be097944e9e3b399c0d48e509e1f06a471f4f0b9f3e3a1c797800d1f213bce03284cc9cc33f4c73081a91e2d3b9e32e90aa9dcb119c31a930d08de10ec1ed4ecd83463df2763c15d02ce3cfa3c7cf9f07364032074c0e90f1d3aee0d38e529c4f06a47134e659ebe3cec32e8f549bb337647324e6d81be0032712c0df1c49399e71f8e6d0cba3982352c6a5023539467748f230cba3c5a709d0d31b8b410c32e90e09a870a744e349519c2625425cdcf811e2a068c7e74a139a86330249fcf1f1fb2068c7c4437386e60e1a37dcee903463db2329cfdd1f3d04bea09812e8b133e546e28ee285a30e7c80c429f8c6a11ba097c12f02fa3ea42ab942f026a05c45cd412f853e04bcad08653025e06fc37d412f9f52155c14f812f0b06284a097cf8d16f63ea4329817701021094214931b053e195c16887570aae154439c8e071ca245fc195922f05e6008c0e685891eb23f5c49f819d070e3c040978f1c927f119c49f4e519f1a2dec7d4865302ee0204214829f0cae0b442ab85510df6070476346fb9f1a2dec7d4865302ee0204212855108ce10a43ab8557053e1bec8fb83871e0104be009812e8ca73ea42ab8652973700945cd4e2582c200326e2c1a91c711d562fd87549737035c0e4485d88ce00a421f885c959f0e1c5a14ab185c65bea509c397039927c678e81a91ccd1d263a48f9a929b39447dc48c79f2e39c23a4ce3d03523b9233fc5f50c0a11a2330c369070d161e170831a853f0e5c2a88f8d0cc219fc2c3865721ca1804187918d084a50e414f96428e8f09a446146f985ce0c6a33fc67f02fa1984a178fac8cff195c7c68fa90cc21c1c33f84290bae4ef43f3864f0df119fe1cb87470e921ce43f58f590eae004c7c685870a1a0d248bf82e1063e07dc56a867f118e49ecb0b8ace8e931ce43f58f590aae195c7c686610b0e46347668ebb1e163e723a3c7470cc23ea42b587070c661d24a5747479f1a3a5c8bf85570aa2195c330918d1d8d1be631994ae8cc3161c39c86570a1a15442ab87570cc218e4b2b846728d20ac421294330a363b9c0be8f01002627bc4fc89f513be1ad483446618b0e1ce4330817d0a364c6c0be851b085215449fa8e971eb2422a330c6570b0e3ea47c687570aae154439c8f010e8e004c4fc89d30df23d8433095d5103a2e6c0c18ef31b891be635a89ef0a1a1be44ef47479f1a195c28685af2bd24ef400989f90c2a284c9c389be8df71d5c2a887390a1a004c4ef89ef13f2274c35a86f9a0d248e44fa89f1129a582cae446618cc60b3c7a745878cae161c2b685d70b0e15b42b587390aa23d646f945878aa21d5c7d486f92b72161c14a82a728521bec33081770a36524c2128601061d1bee3a487471562008c78746618df256e42c385571e96073a2c3cb7b0df2154432b866108ce10947b084670df610ec1ed863928d21c1c15685870416575c63a46618cae1984a4a85d68cc3195c7b08fb71f1a2dec3ab85570aa21ce47e2851b2636524c2f98603055a3f0414f8e25127e3d6474b838506ae19827e2c5571f5205dc329c65329253ede2128fb702ee146a7c6c07f1f19194e3a48653270924fe73390d121ba42d449f8f1c9f8315a44d1820907093ede2ab86f91f52109447d95d5286a198c74b87571562) (ReplayFast.packedGroup 6 0x1b5c28793db0196235c55c885110d207a48788af515260f8e31396b282df04fc22b83e30c9205ba22bcabb155212cc2878621276e07a47e288d71582049c42888690c4e5acc54143e59556281cb99436785aa223a131c26306ce0f8a09fc6db027d0f8e5648ac30db60e3432197331575098e32486e702de098c1b3c6d7027e12da131cac915762aa426e81e915062b04011891882df1b9c2d6859310523352039c07302de098a064c3e72d8a224c44c91c9246e217c294848b09e20614064813d03a1098ea27873908f105be03982630e7205bcb948b6882df513c39c816f002630220b7c739292a36240098abd12fa301c4bf816e862716dc5e684e10b2d098e039944f00e6098c39c801315a5098ea4a944f0c2a1ce40098abb0c8a2b42111d6c529ae5a920b7c5650dfa185435a85b70daa5a9465d88d911ae225c43b88690a3e165c32f93e10de608d41f184a308ee05bc3bc887f0fb2098c11142bf8626471a15ed6f50ee2236c9ed4283a0f241dc2728f4084cb44b4906413f8c8e1a12039c073027e2b8a0c3c22d120904fe570813f17ca191c5bc86d30d0904fe54d81078c2a18fc36990e480e701cc5808107171e185436b871511ae21444348b730a1e1ed43fe87ff296a43c408e83490b5e2e2c585810d8fb6161a083c1071592043430a8cbd15d9043662a85430d6a0d9a083caff15921d740838ab9019714e42c980cb238d041e320861521e6127446c88d71e6a21dc434865f0b5e2b5c10886d70506143c57a90f11d2e2a4a065d0c521be13a42418f5b037e3aca039c4a90eba01cc5b28549171a4834472886901962dc43ff850f0b5e16ec86d8b891f1a3ea474b82c72592411a065c385211d01ce03992470dda1d145754073871a1d745638549235a427c84788e711ca0e141c3927b10a221a4065851300e630943fe84b30ffe24bc2d78e9718b9032e21e8539021a157a039d1ad11ce21dc41e883911ca15241c686db085e185c24e845700e64804ae396d10912012c1f282bd057e099413185af01963a5c3c88c1b0eca512c259813f023e061c16e81068a272eb43ff85af1d2e2f0a254c5130eea185431f8a970a9212a23bacb631ede2dba289c513071a1b6c3ba86b527562f9a289c38d0db6144c35a8ac50c8e1524a639733100a18840c291c717552f9e6098bed0c8e5cca3bac6db031e15143ba48df89ba2a22309c54311bd0bd643486bb0c2616ec17a8be6911f049c3ee4645ad8a535c38a45df912e216c3224525add6451453a4367a4e60d9a1b1c363111d0d9e0c783670bbe14924abc1b5092d19164ab86448cc7110c33143678e222344435818f0a4a148c2f7869106cd44ae15d803c915f5c5c45791a8a2535a6c8795127872223ba436c19d2aca21b2891c37b238944866768346a23f16ec9dc48ef833a4584477511da10e3d24272908ea22b57146ee48b3896622ca887c2d50d7617b638185ec91bf063c46f510d89725b02881c5af2ded43e636d929d0c36236446b933b112e21a42d990f909b1144ea4186db0a262342880c5b7146143ee30a86b50c7e5a9499d88d911ae225c43485b7114643e627086f2a1cb1ad47de4db98d8236e2870c6fd0d7e12cc9bb93b6a1bb0fcc62650d1870a2d0a22fc0c72286118422f862b013211a2861c2e1068d22ce36388b29fb334947ec8d06a17f555c68c4ecd9dfe3b347dd50bd92a21c945a147d5a55e3e7a3a1c2d50faa4f52299c38d2a161d0a298c531244e250429950b5839a0cac0e442e5870a0e1c1728209063914ce9138532995f1aac3508cae8a67254483e8532a163540423450a3a5461c946b94e679e1e3e7a329cd710ca606947334d09a6263422657c6ad195e2232849c5f90c0219ca844c609092d3dbeb9891ac9dd7390477581a71edd3fb67288fed1ccd41f638485f90c0210f4a574f139b1a3f92768c79b104a3b42144c4230512362a707c2431e2537ee00283bf1bf500d601b80351c1d41c618583569f47173c2e680809dfb58fc190458197fe160276ec5f90c0219da114c6a30d5e08a25e2c41d08324342094c1690251250e4a1901e93ff3e8c71c4747978a3da2319c70908861d1c76e45a3a2a6022a2c8c6330b21000e2d1893a80034574000876b0f22000c6e1479f8f3e27fc7ff4e8f9d1e3bf2835c4b908664c0a2d1c6950b4541a60119436a0b733d4a655057a2ba1eea175c2eb068538c671887baa0ab029c69c50538c7e4702459c2d51165413e1af8b2aa0972ec42278a66a04718fcb4941eb8b0650640f541ffa64207fa7fec26900613f7e9f191af0c060a3cb0e4fdb84120fea2b1c5630c2644027c5c6bb05aa0e343494edd8c5a479a69dc0051dba23c469d4e95ab42031404c84968c9f3c8473581a91fb511fea4981590c9e11fa4fecf8b1cd6069c790400d93fa0e7c74a8ffd001a3cf2742c8c71d093c36121823b046a3f7a489d7031e1907ae0f589131f4d40862fe85f5070619ca4aac183243d244e0f5891312a940763028caf21ed405e0268053092540561168030a01712d48995003831e1b42162c2c3058a0202684cd09068131160e7836903912ee65dc83c918893ffe31593fa9ff70fdc53a481ba3961c4c468886b21d6206a7f1c38d15453dfe18e83889ea33fec7784f3f887e035a430c5ab10c13cd630a91a529053cce2068fe29e13)))) (q (q (ReplayFast.packedGroup 6 0x2a2222bc38d0da60b5435d834b101a354a1f2c44f1445062e3408488819715148e0407381962a94039941303150f8e7dd8e53034a3df21e2d08720da420420c92b1036e3a740f38f7c86cf19344b695c52111062e065818b00e6032c1f1836703b649a41e283e52e7e33dc0de912487cb0f941e285590a7249a4384845719ca1a6c35186ab098a51fc2458f09093e11c419d849289170f142ac853907ca115c67284b10d364ac46548901092618eca6183e109524acc8cf88e510d258ec24544a998862f446348c2918ce31842878a00894743b48cf449f8a723c2485084711202124ca61963a88af06dc0d981b52c32124c8a29099213e395c84d8f4d212e13942288bb287cb076c0ee8443202e19443738ca9092203540de81b907f20fcc7898d0104b216021e2c5550eba48240da973e86cf01cc06583e308861c2480b85610ab614e41b383e51fba5cfc29692691b0e0354ae283e1228a4aac959919f11ca21a424585af078a339466d869b0d461aac963863300fa0e1c1868b42878b070c1e2802308ad122ea0b8c3b0ffe308222bd683156e2b5457c849f15e50f9603980cb07c63b7a1b3c4430e12405c2b686510dce32a424880d501a657141fc83f306ce33d43ae822d0b964ebc5f185c50cda0534367860f06865c2c1348c9b159d0f8e1f283e3202e0f9424584570eba4d22245cf8d08861934b9f852d16aa0354b8e802f2b26230c0e1964288af0f947e0875d08ae339426289412e3a445424944579f1a3ea4167875d0bae50a4adc8e2715f90f9622190170ca21b9c62c8ca9092205340c180d507f2416c1b343c5870a0f121f1c5532412582c0da971d09250f16a14954f11210d9e67888c283172c045708aeb021b0e3443940cb80e6504c03980cb021a062c5be8b73002612cc9db88d911ae49ec428886906ce1ff43ff8b57125e16bcacc8b8a85b705348df418b80e6032c0868ae303160b6c9ed88d710d22b5c1b3c01322061ffa16dc6b51572188438888d110d64434576418b86ce1ad455c927911ae21a456b850f002629a43ff8af50b5e5662086c0730196043435a818b1536192c54e418b8d6a0d9c54a927911ae21444348a9915361ff40f4834b153e0f8c53f410d819601cc086818b06ce122a0c5c10d202e122cb9f852d01aa57545658aad0d7e4edc1af8621071a1b4c46c88d1150e1c3c7de8839225e008c56e85e90bce0d946578d55030a18cc56d8c6f144d0436086862b14ea0f841b386db0d6a30049ed8acd11be24c449688d711a212cc2878023071a1a14428885b10d244bc26a84d709de0d743f085e906ca047caa48ae505b6062c3d483c50ecd0d9e80b864d0a72243466a82692c4904361b3810d21e6235c600885110d22b3446f87e90ffe07a401183bf0b5e5a0c57243678db6405cb9f852d08860354ae295d506ce0f9487988d1225e0e3434285e906ca061467286ab0c660e1c7aa908087cb14b4aea973f2b8a035422187090db6405c1b390f311a244bc1c686850bd20d940c28ce524121a8c35584c70aaa18cc1c38b4307a655ec09a81a52c4227fa1b3c6db15560f9435f850f071a17a432193f90fde047455981850b5e4ebc11688c2835f172486e411d8d6a1bca086cc01155d032e06586b5021a2e3c5be8b730c2a1b5c287871111ae214443487b50fd21ff4a5a811d024e0efc1a48b8b16164d944bd410d81962a8c06580730eba04348808aa0821b18fc30a86b5021a4cac083410d8da61ad422187090dce19442d6863f0c2a531c1c5810d05c236ec26384c5035e07740ed8dbd0062035465441af895214ac2af410d95320e1453f86e7024e11e477f83f922225514a888d08820f2a6c7118a9c81971bf40658457020e31946208c270aca1b749db836721c2235c5a282d310a221a43da87fd0ffe04741a485b3063a161c3338c5e820f520c46b8869035e2b8a065c0730eba032c5718aff2906235c36b885110d2128c56b850f0ffe1ff43da94b50b5e0d2408e810d15e9032e328856d020e1ad47f18adf0c961b6c269869105a60b545698ae9151e143cb99870908864fe437b85db06923f1408e831d0196161a0d7cafb035e2b5a271c6db21f62b9a254c1cb029a339426286510dce4c4c67281cd0d5e131c06a80d31b7a00c223cc6510921115e23c84570db22b72251cae3070a36ac8478aff0c2a2b5c54984b3024e36e42718fc4891700cc56c44798db6115e6a6868481970a441c3407380e6576406543518dda0d44299413f80262f72019c18f09d60e3401988b922fa0d8a065c13f154a04fc03980cb16022bac5708ac7057b184c3b888e9071a4d1a09fc073019604fc22b8b8516fa0af45b3445788f2300422b447996ea05bc5ae413f827e11e4241c48315c5122634686870d1e17b42934483857a2b2223cc13f01962bb209fc13f08ef206c6008abc827f032c55f813f15b1115e40d8b5a84c70f244a488530fd1032e0658aa501962c045708263158e46b447388e524f621444348ad509660d7c3fe87ff0fd22a4449785af077e008cb418af284c72b845638549235a239442d8ab723aa1a8c56a83092d4e5ba20b7c54902dd032e0658a9b154e098c315843d0a72164c23794d9152e15245fd4263952a44a454b416f970646549ed40cb81962b8c55e86470da60e34b998aca8197098c0b78ac915ae) (q (ReplayFast.packedGroup 6 0x2c843698d52832f14ec41b87350d36166a0c3c187159a063629d834515ae063431a965720aa28920c6caab089e28920c3c187182a1b6c22b41878a76482456b81850c7e1b6c6a98a8482830e3475788e711c623ac3f2910b0ee61dfc51441138dae2bb47c58a88811301cc68f808900e6061c0898b67171e2df45b990ff02822e142a1929710de214442d87b50fd20c2409383bf07ce2c2c55080232dc635545ab931f171505065b9853b2c1614f496f8529261a0f745ab819700462e2c09c89211615044e0c3808900e6044c0c6814116b609ee2a38265a83e1dc44748b82841b1b249e28c32828301cc044818702260634b8c85450dfe2d8c4ae895b0eb61ae4287820d0a7e5b8c9868b03123e049c053900b0f6a144c21b8435109a215c16b82d90ec6211c3dc87a511ee06c40af8140841b18a42a284b5169251449118b5f098a21ba0c6c11316d25c645ac411382262de45b48b750eb614ecb05853d25be14a498683dd169a065c0118b77027224845834113831a1b4c382854904ca12cc13d86290eb6083429f853d23564c346ce891f16fe143c0898aa10c920fb2106c4b30a9208345a786b90a1e46b4472885110d2135437983bf079216bc9718b7e84f715244b28b810a76582c4d1802719ea46b4472885b10d223dc18487fd027a0f9c1a48aa10dce532a132cb6f16d608363ad853b21bd06365ac8b6316ba1d6c29d960b25be14f4294930d07ba065c5a4802316be04e44908b02830f0224039818716ce2df45b984b3031a2e142a191d110de214443487e9077e143c36b87ff296a16bc9718b8a831b2dcc5b3853b002614f49868b5711022e2a0c3c089030e06345ad8b690a8e0994a0f418d89721514369863f1c46238c8e491d10c7e388c47191c911ca21a442d8851097215145ac86b90a1e1ff418487ff113e1fa49c6924108220eb42db81890319061e044807305d62a6c54b8635235a23944288869030e2dac287827b09522dfa0c3d1ad11ca21a442888e710ee225c93d86350da618fc37f853d1d6e1c7c0c3835d1d6e14f432b896119aa0bdc1c08a3d041a186415d8682830f475435186af087a471c29f88690c6a11bc17a8b6d12c65b143fe8cd5030e2a8217ad1c71d6e066c8ea84b110d214fc35b85bb05ea1ffca4d8b0506fe579a17bd1d50d5e14f475b871f19aa15c431a83d10416218c8ce859f05ed0bae03980890ac62a6c2a4863f235a239c472853310b621a4175849d219d0bae4ac8b4f169615fc3fe88f713462a841a4813d0dce08b4175456396b22d6c4af8b4916ba12cc287853b2c1601544d18b5f004e00ac31786c91d1a0c5c09c83811606164409396651e3114ce41c853b16d62d3c217849d057a18745bf41e38c321adc2dd81e30ac502260398d1f011114c612f8a2e81130224039452b9caa30546068a65175e12e4b2545298c521d6c397449f893e5942278cb3b05aa13c21a8c64706a1144e28787dd198a4fd46f244f18696232c49141ff879207fc30e44578c7e2c8c1c682d50fc21fdc40a845689a7143cb5444719666222c61b4453967629cc4458c4a87cb4c149f04351831e10cc2a3835085bf529c0539676857b1274229408981120f9415e8ac915da2b5c87f87af031e21c443788750fca1fec3dc92350e862a4c9da96e31466416455c42bd857a11c416f941f0a8e1bb2244c10d150d0b7e1c682de88e32ba456c8abf071a1d6c36d8647268e239c471910b11662d8454496e3276a2abcb4b8a28857b2aec56682bd15950f96044853b07ca14f48e3875b030a43fc7f18ad3158a2b7c8d6884911c62a3c8858345111228ba1f2c53b01121c0c1f28aff15c62ae456b86290eb612cc397930d00462bd436b850f15260b5449e43e58a7602241f2960b25be4c340c283dd08e2191c24484d321be42dc2a483c915b5134e55a862906be1cbc0118a8089132b4c36986291aa61cbc0118a8488e32aa455d92e715810f9629d875b15a62b1456f84890a1e15240c290d70aae3ea4298408981120f942388ae315da2b5c36b85eb1526008cb7e44718a7e18d4269818f13061b4c2388345279617bc12f83510a8e288a269cacd15b22afc2a4850f235a503c4728ae5098b214443484a98d920d721f2c08907ca2b245718ab915da2b5c24e86d7280a150c35c850f21ce17ac98f918514662a4c7fc8af487cb260c1f284a9098a5a143b888e909a6151c90644d3ad1e2af2262cad9157e22042a4842f093a2e0c6df8ae489532aec5668acb085e4c5a24fd1d323510f965578d6715590b7e55e8873157d022604482df1d6e14f438f96fd15ad0b7e044853b15922ae456b801311024c3457a40898cae14ec4c183e50c6a47548e3843d0d5e1a8c263818503360e343698eaf1aa6239c47288e311d649ec3f2886922161dcc3bf836504b60b7c32a849f068a02245128a2711fe0efc3ff91ed0b5e32fc515449f950e243c54287fd1346061e1a4818687cb14ec1c683e5093e0d1475788e711c623ac3f2910b0ee61dfc5128a21296e10bc24e84531455127e1c68eaf11ce239447587fb0ee6115c5408a85085e1274440845315150f9655d83e506be0d14541448b955a113c51343e587ca2aa2244cfe30da6368c5628adf156a191c8d68d5311ce2a3cb4b8345145d11c61c68eaf11ca238c47587fb23921dcc22b8a870e8a) (ReplayFast.packedGroup 6 0x150c0648c208753313c5f78c2f1672314c36b85b72d8a4c14b8d43138c8216dc2f142ff824601cc1ca82ff07524d3ca2783950fd61ce43ac831315be36240098fb9197616dc60343a98246513c039812305fe0e543f587390eb20c4c1d48be5166226244c584330d824de400988d711a2236c46e87fb10d221ac3db8773295a03921d4c6b52d4a235c4348013180e1b542db971b150d0c4e18986b5075249ccb7a43a98eb225ba189c3950fd618546c486b50e222364468889710d61b5c25c91f7030a148c1898d1c85ff15a456c8569157e513c1ca87eb0ad21ce43ac82ff0c2a166444b96c50026304217fc0131825048e212812305fe2c02142d1fb2362180ca3494e12ddd032e09380ca8357520c4438a7c8153188c25c82bb110e236446888db11ba1f9443b886b0f6e1dcc36f956b0bde179c48a82852372199411f80a90836401c0ea81ab02ce0ea221ad37929062d12212c12308ee120a17ec5fb0c5a318a091c07302460bf2208d34f05924092091c0730246449c57641978c5611ba091c073224e048c9ed88d121d6065a1eac6d703150ece1f388d90bbe235a17fcac72e322b8217ed12715d50bde8938ad88247449c55f40e58696149c34486912e3643c417e82ff083a08fc091877d03ae06b407283a8833f06748ed819f2c8e33e406285552d462d0a17ac19d23b6591c67c85a90aaa50045a1419b833a33e20cbd1ad15b1062e97f971a820f004c5d740cb8a1e402a045cb97015a294a039c0892826015602a8aa700aa2a6c083807301120154045818b032e061c164819b154618fc06582bb05ee411a105c5bb1455066e1648b4f147635142a29046832f062c29d8443106e4824986969d2b36588c3148dd1059228ec6a29042830f18a40c3410780aa2a6c02a83ed00e6022402a819701160f543ad819b020e2e049b8820a820f1d6c31f810711ce1f9417a83b301960aecb288a9d0bde4c5a1d9c2c9169e28ec6a28545207d0bd631f875b05921c9417a80cb0576406c17bc5451539032e36d8a3f019628f217ac75b05922d2c51d8d450a1e0bd20cdc19707aa1d6c045853b2412588c551853b2412066c41b84c72c161d6c16483d505ee287c15d900485ef281c4ac8a3b1a8a521417b8b5084171514551863f020e238c8e492231529065e04583810db61d6c1648a99032e10d42a28411151a406c1ce8740832f14ec41b820b2411022e54d83b3276a065c21a808b16163ebc5b9408b831a18dc0328705084a4a0c045864d0a8a25b452390d51cd62a5422890b8886b2c247d78b6a87670ecc3ad83ed084b2a8c28e863f020e10462a284b911c6472491188e510a22a6454a884f077e1fa21d9c3b307db004c5b943b387660d1429d8a9c87671b4c54c8a7f0a1e049c8788c350f690d9636d854520a50baeba3931680ab0224a098054811714fc7ef40558116015457142d98576043612f96510fbe21ac89788ce80ab022c039808900aa063c17582d9021a0d94b42887110ea1f943dc923516810d96086818b1571043602a8637276a0d94086853f109e595c97790170ab23e3421295f886cb063cb42886f10ea1fec3dc92350e862a4a086c10d16250bae045801305b3022c56b410d8dae12e40c7910f221a2ae2045c07301120154086808b0c521d6cb61928304ae0634163875b0da617ac9da84888117043403980890116015425a818f0da60e344cc88e323422b7a086c073011201540868aca83175b8c1c091aa828310c40c585f08117043402ac08b00aa0b641758c3118aa43fc31496c32506095c0a093b509e10bae16c808b05d618a43ad96c32506095c0a0875b276a413c1c6884915110bae16c805515d10b6604580550a7620dc34d852905b243fcb7e930d179e566c9738c5e85b314ec41b869b0a52482416c82eb0416065a175c53b106e1a6c2949209030a0b641ea8ab52c460b247f1853115be28bc1b280ad1c7a0a6c403839f0fe10b661a2835f151d022e02a808b1599061eb61928304ae05060c682c6811714ec41b869b0a522b4a02ac18700aa0f54045865705b20bac0a0850f14e62ef400982bb015a00f416483b287ab008c31a84390a7e213cb2b945b1faa168c249414185b2061c02a808b02810ece17a818d207a031c2a98e3f1f3e399c0d28309ab723db217ac55107650b660c3805501160d149da853f002618dc56c863f00461b6c1c6919f11ca2144434835d05b10bae8258c30811714ec1a2808b05d6195c164848b05e90bae29d92090116066c41b86570a760d1416484c72c160bac17ac2110026410a175c34505d5022e29d83452c1618d442796571d6e25dc1ea8fd501150bae17582f505ef18bc18b42f591fe113c48b42eb871a3abc28788e711c623ac41687e522161dcc3bf8a2a80ab061c02a82eb209e30c2175c19700260d7c5434113a26e312a02ac18700aa12cc08940558a7620dc34d80550b361cd202ac53b106e4824aa7820b00aa004a105d54f0a760e0475b8e8d2c46566c78085571271015631f853b241220dc36d81850966195c2878055109e405c1df82f70e020bd202ac63f0d360bac02a82f506123c64093890f13461644105965d23390c26b058b7b2cca16444d142f59aa62a2a175cd5315010b6655784d315c90b5eaa7942900e106367d494b2830f061c6068c030c7e14ec9048185031a))) (q (ReplayFast.packedGroup 6 0x984b498a2715be2a1c4458ada84c328a45748a8911162b9212ecd4d059206b40eb81e518d6066a0f2cfb915bd075e7628ae8835f1d6cae182c90356084400981d70c0618340d7849083af004c39295c30356062c8fd80c50eb646c40d681b5092606be8a28de918b506b63a493430ab506aeae18651072247ec37385ad0356462c17882a48357194437385ad07221c2c0a68e950ada047438f87230e4a44640d5860d06da0b6c18682ff12a256eca5d81b9092d06ae328856d0e1646c4307819507750676aa78f0083373514510418b8c6a14fc4279657228a25d20a6c6510c6a14fc952914f2b4251a208ec53b033a4822082c53b133903260549413019102a60648073003a008c054839111de4d3c0c5814d020a2c04955811c83170e444778b010eba4d3c96482c9208e3124570411d956e2b846358aea820b05d432684390c5629d429296eb1bf60fe41f983db236a171c13540a9803a032403980a9020a01cc0648a1b029a0f9c369864d0cae0e449a788ef0dfa008c23a811d18024f6c513892512522ab456e88d911a2236c35a8623015a10c42b2864310721edc44d84592e0a096c12e82612362061468b81ad097612f40eb875e823b28a456c8ae7155e188c35a88870c8643e4056933b11b2235c57287e5112e21a4313811d0b5e19dc3e682b50501047645184e1023905361c8934f02ea23bc0a688f3035505d632695a1254e3a52082c39111de0414600892b15be28c42d785b703362b72082c391269e0cfc5748933033618fc76285af197502a603980c9003a02a41c8934f11de286c1798359096e062c0d583e715f62ae4571894712962bb457a86dd0b6610c425c86bd17c25bcc0ba81e5078604120d5d0170b9606bc68081aa829b405c1c886e70b9606bc0cd8d010ce25b4c0408355029a45a2148c0ad177906ae15c855e83371b9c8fd8a1b0722008c385812305fe0d548bc40a98eba0e44477934f0dfa0bcc23a835904220b242088d7f15da06ac46c88d70fca2bfc5718947129628cc1c784b901521ad436b880f030a062445a91b10f2e096c0f29380831719342b595990c4e23cc2e785cd252209acb108d9b080505d6a6d93da803b01cc064801d03162b84174839114ba06544778a1b02ea066c32682fd202e4a0c948825704d6183421c844118ee462c1c482972c1e0cec94981b50a82157a0cdc6db05d20e4452e8195030a47ec5758697117e2bf44a28a9106961aecb8d93e10b5e048c57c417585d20e4452e818511de1d740ba92ab2d262baa0c5c01d1601039617787b4803b0bd40648073003a03940c5864d202e300435a871311b2225c1c88a1b05d20bf452e9283252206542d7825704d6183463b918b07120a5c796960f044220fc56e418b80e603240728c0107220ba452e819515be47ec51885af0b6e2b74495812281cb03943269017031610942b685cb035e0e4417491fb05fa340452e929104d615840ca844118ee25541168e62831721b41c4819a81cb0e441748a5d05ee0e444778ae9032a0e4447791fb146216bc27189330245007617a80c900e607840c5801d0c9a039459993db11a221ac1c882e905fa29749419291030a095c36f842d04d50396064801d0c9a01cc17a818b03c21b049bc88d711a2236c46e87fb10d221ac3db877307220ba417e8a5d25064a440c2825704d610b436f94271326263c072426b892e45448f9401d886a235c434801d18822d141a587fd184d0076549807307220ba452e81850c2a032417a818b086a23743b988db0f6e234443588d710d21fec36082911326263c1a593e1187a09ac00e80e485230e441748a5d030a10d4468886b0dbe09ac1a588d710d21b043fe93e1184509ae216839105d229740ca91fb03c21c2c32886e708f20f542d683f904d657bc01882912c1d062e0f08457086e405c17e8cc3250630c42d786d7075223cc1f38bbd21e6062c59d44578fae1b04a24845711ae0e4443488ef18a20d2c9f0445787220ba4373926719862bb221bc99f198631521eac3890592084480f433f95d2138c56c42f5867e0324039875d07aa0bd4212839114360ba41f38a5d030a300435a871311ae234446d88dd124a2a1c4948aad0ff621a443587b70ee610c4b9d80e4884b286c1f38a8915b22abc1a590f311ae21a43fe8acc85eb405c0ce886d13420e2417a43d580e6032419f875d03c20f9c1ea801307220ba452e8185084a1ad45998993176a263c389843111ae234446d88dd0ff621a443587b70ee60392212c4b9084a3a9c589442589721b0468b810687cf1934953852523be56821ead0170026330c60a433f80e603243ae8175a02e19441c882e923f60bf42e581af14ba34040ca81230ce205d41c4918b054b52c4306857b006105d60d786e705d219442b6870b04d657bc67d960f045a20a415182a5067e0d1c0ba8f228753312c59d83d525390bfe37391fb189a56ac09183f3045606540a9893682471b9c62695ab07f24052064c07302460bfc064944f15c21d6439c8973072a1fac9a784250b6e15a41ca87eb0eb20ea416492c9086e150c1f3904528ae40b221bc7391a25109639c8d328753313c5f78c5314e218f42db96c510b246e2064c123289e0bfc0918073072a1fac2b487390eb20ea40648013181503263ac8afd0dae12e41ca87eb0e7236240098bdb0866) (q (ReplayFast.packedGroup 6 0x314130820d05ae151cb8c8b8311c64724a0f8aca8357151c323971903550b5e16b82db15b21b6c28791ad11ce239441c885110d20d748788b11166a10bc63742db98062e942a480ad1cd50b5e51b8a5b1f5e299a106c261041a2b5c57182bdadea21bc42887b5024e2a4a065c433284229ac5328a390a86032a106d42114e62cec6188bbd182a044c28781270696501421780ad0c4a135c42988571072200422d83bf0419098656481c703d62aec1308b95162e02b4093834b1c8a544470b4261896a1b6c2a28261161a09ae09385d30f69098636d84311b3e21c4437883910a221a4637850f06ba43c458d41eb948a293c51a8a5108621aec28781270a8a402a0e3cb1917aa3ebc5ef414d819214fc0398133020a048cae181cd038e10cc0a686470a8e4c5c0d58265181222bc5d141ab949229640cfc6d3238105360cf814d03d6098462081ab17690986b7a886f10a221a407281ab090e2c4a0f5c43314d6293453e96f50c820af443841c780e6032409195c30266041429f81cd0e561cb438581eb043e071caa2954f05920a0409d81392a2201f403d807502b600b40158025021e035c1eb83ff22120874a4b8e0714be0cdc6b785d91bde0de43299274843f2c7c5f48faf17b907ae1308a56839b09ac0e6821f03d60b344578b11050a2ec2166cb37185a0a16369850f2e4e43c210fcc55115e2ef20e6ca73043e0732135ca5317da2f545ef808b0576143c9fa82c92079071e1308ac50c7e09ac0e38b95161a15140938f20838f0aec1b280ad162e049c0e3426b97a631ac5c9426194aa2914527836514a1087e3238a6f1496299c2178de1235907fe0e681eb03fe311c59b9137177507fe15d88af176e2c445318127043e3ba20f5cc1318062e948d49183235907365378a37149628ac52d8a67093a1b1c09381fe81172c645298bed01162f5409382bb038f3ba44e38e1683570aec8d4849f106a096c435835a833f14ac613414da7e214acb6f814d0316150cb258ab8831736cc599414d9afa28e45358a4d1456049c24e81fe826f247c14285831f521562062c0c5018e350cb228029004e01e403b867b0c9244242ea413380e6032409195c3026e47e40a68133031607740ed81b3036e0ba48c582fd0bf61a5439b418baa9e3c042c18fa90ab504ce8fc95c3033e04cc0c5414d8192048c03995c3026e067c009814d0eb60b24508418b8a7e1554b11954f1ae5053629f814c826f03243ad80730246570c3929127031606ac0e395c30eb6449c13591270e4a1d6cae18137038f04cc8824137ab8604dc8fd95e6826f076c0ee875b2b8604dc6c78261035904de8888137004a035c1c881d08357062c03980c90246449cae181aa835b06b42a3854517c906b65f68549185906ae06487250eb601cc16481cd03560da40f580c90eb60b2439281ac83570734064875b05921c9403981ab142e56848888391038d0736064875b039a09ae0c2826b0266075c0f2906b158909ae75f8fb91d8a04cc83541cd819201cc13595a107220732140c0c52df2031a135d0bd22220e448fd81c701ae01d409d42619ec60aec75f8fb91d8a1aec099843306962d1c45b85af0b7646c45168e470c061b9cb76425da64a11a421f915b00f2450a0d5cf9b1ed6069471e418d9f4e59d4777418b80e60324091912700260e44174818b031a07740ed81b305fa1b9c87f813f21fa39546068c2308665014b62889522f5063603980c90246062c1c895c30e4a0634a1e81ea831b01cc06481230316570caa783910eb61c94782818d030e0e641648748831b1d6c910874900263fc487f418ba3f6570c3929127002646c40c595e728d205320c5c75b2b86084416483910e4a285c88881c729b20a020c3ceef1f4e06a4721414da1fe14ac09f41338f02151484a4123819201cc08e912306f6008ca2d8d59072247ec8c591f905e252c42fd86030c1a249c80b8491062e0fe4a61411d819201cc38581ab04ba053408e839105d2462c8fc85fb0e621a540c682d703b606cc17e411d80e6032412e81ab030e062c0c3870b029a47ec06282e9072204741668185032a0b6c0ee81db036a06cc099812305fa1a546a6847504c2124ca61826a84c318bc39682610f1e0bd62a290de85b70b340c2818705921c2c0a691fb018a0e4408e806d2292399c327919b0e76075cb4981e4859b061c164870b029a47ec0628391023a0b6c09d82a913fa075c2a281e4831747ec17483910e1609740a681ab0316065416681dd03b606d40d9813302460bf434a82c904220bd417b42fd868e0d046da8bfe85ef1cbc2a98493228a530cb838c5a85eb1cb4821412385d21b9ca5d92672b76048a166c1ab04ba1c2c0a6818b2a9e06ac12e870b029a0b2410891fb018a399a089ca7316762ef40898c1483170b2410891fb018a0e4416d813b055105360a6818a857318a432696c3054b0b34339425d83560df491593ef0b0a06dc0c682d6835f3904aef8fa08357570c0d5818b072247ec06281af231647e4301860d12ae1d6c164825d03165a642488891228a0e741e9819a84bb5a642c441af8e4a570c0d5818b23f603141c8875b023a0b240d7825d0c0618341b68281092245146f482612a8a363c2a281e508c90a060e59111217909763ad8d4d0e4a062c8fd80c5023a46c40c2825d036a124c8a28de904d7) (ReplayFast.packedGroup 6 0x13dc9464003803a00642ad93f50192000c01c8eed1f6d00e62ad85170a3203dc76c943d2e1a50a414782a105321d7449d8e8d0d2a1a6c34e8bfd2b4a07d401c81cd18ea070418794f12e7100e628b802d02aa54041c74003803a00642ad93f506f21c1401c8fb70e3e000c0c6946322fe056437491f50502260412881c906460c544bc8f290d61000e00180190ab64fd401c839f142d00e61bc801d0032156c28b8095007250648bf86e903be160ca14825100de0e741cc4039812a000c1bc801d0032156c9fa84df007207040e18e2b1bb21ba40ef878b00de045c261925b0a160a241ce8e8d1e8a422ca8083211c1e12ac130439d8e3e39cc1c0436d808e1eec3df87a31f1e1dea130c0471e0e3b0420d9574818b0db45fc4039812a007437481df0189000e1bc8705003a00642ad93f5000609847db871f0e4600e48bf946302b20a044c08251039225e418a8f292b8100e600e855b27ea3c6c7db870502b20724ad095c500ca0a541518281091a00e2130c01904c23ed21ccc93b288a500a1c7c84f02a211a421d886084c3000c04a83790e0a007438f83690f1601bc1c0802109860982001c01d23ea007498983790032156c28c8517012a0e3c001941903be2ffc03786108007067c0e780032b410e3e00e80190ab6146428b943b071e506470a438fa876465c00e437981921d7201ccb9b142e03b40c68241089a00e47698fcb02ce012c206847b200d00e601b80391d950db623d84811d490d6e0ac86e91a11087e98981590dd2087a19fc8251da2058c75c42db85b60cfc865841721490a2614485a509090bd6268851485b710641b641aba2ee06ac236807925790a166418c890d4a00c210fc4a105fd06967d981a51eed06be37482bc835745cc79f846c833f056400e4019803a05642a8801d05b600642aa95c5280204840e4416d827e43fc24e810682431ba41ad4019803a077c00c409b973a52145cc40198aa20b6c00e94c9003a0564064875d013601942a8801d0a061c7439087250e0a155416d86e9115a052c26084c3217a0484b46970f1d1e0064aa6824f0436253c2ce9186813703242a8801d0a061d7438e87210e4a1c142aa82db0dd222b40a584b10d5e1aac85e803d1c5e05b410f970b2e1e0a1404d84a12c5a037417a838b043a0b242c48211035e24146da95fb129a3c3432e86d324ea067c9c781aa835f3a2c194894d0de206ba16dc0c905b50db6209841b215d0d6e04a81df05fd0cfe20a841d21510c0604a81a100420bfa10fc21f1f650bfeb878c8702aa068217bcca51a310bd602380451ced0b6e29f875c85af052c5a182cd83be0e1215ec159280e465a148c48103cd05b60b68ecf02d23eca142c419082641ba0b6c16d02ca3bda140c159265109de66c8d18834b0694725426b9e4a39f47128f6683fb3dd477a81a71c9100f677a81fd007909967248f75034a00f2131d25b0d62014464181ed1f2d09860328c3e843f3bdc0d48e4a841b09a464141ff8b3a19520f5c1eb0e8d07f60d48e48839b1cdc780869d012a0dbc0d041c788321df20a5c13b02724fd40a5419f9ec62a3a064c01d28260e5c0ac86e101924e142ab81db02a7141435782fc81930e5c3f5941302b21b8403c8077268a45fc23f401d803a0324a27414da10a139c7a341379ef63bec0d38e4e826703dc2658460824f069c77c411da78e01ca064c01d0eae0322089cef11ee6069c722408b81163df2072cee31c72069c7b4408b9d763bfa01ecfcf0e4a3ec200ec01d026600f48d58055020a0474ae1913501160534089408b826600f48d5913500aa041408e95c301ca022c31487310d3a5bec0938137162e2c3c59086470a8e067a09bd7190a8a2c3458a931f1635049e0a98e528117015408e8133007a570c07291ab020a2c740e6808b024e2cc458b88af161d049e98b8c6b08662c32072c133007a46ac89a8055020a0474ae181270c521cc434e96fb0116039409b8e53038e02b42a38b94838f394c0568b9504ca2e8a09bcbb103fa2b32072c6db01ca5c642a284b904d62aea072c6db159a071c323854918fe4e5c39e408b81160392093c133007a46ac89a8055020a0474ae181cd011604dc0938eff2a220b24aa290e883d706944ff41e3a30231ba0d5ca6f1776311c89b8c12831701cc06483950eae1d420a9cb11015a28da091c29114e5032e27084e91e8503160378d8d0342054c7f2403d819204cc06280730246570c065803d031609ec17a92c3162d062e55d9719159504de36981370866191c2a3972d11ce238c93d88772392062c5928b2703c62c820c5c52109724dc488f8c04826f2f6458a888b17ad022e0d581ea807b4c3408280e5159a062c01e81371bfa0b3201ec0e5159a022c01e8bb1165607f689b8c2a807b4b0c5888b35015a1dbc13182770079022e04595452a9e0a047c8418b959a2fac58c8bdf03fa1adc1a581270ffa0e8418040e5946e294c52d828514cd032e03980c9024604cc062930d020a570c0ff814d019604dc10f80e508e23102072c18b2dea21bc428886901ca31fc59e86d70a1e52d20c5cc271652222c60e40cb8196295a0a6c14d041a2b5c15e818a841b29ac5328a4d1456150c98f41ff8226114c09b8c54811707fc045414d97ee2c7c5d08a57226e2f72062c0c900e604cc08281232b8614fc396872b029a))))) (q (q (q (ReplayFast.packedGroup 6 0x3600e81df02b20034050931303961284037821f0c22060c78140a1801a00740ef86e902b206ac00080e92e1e070c168819d0f0e0e041c2839d0c5a1c7c032801f004a0284a0c8db503fa33ec64e934485a3077c03786e902b21e2c04a802109860bfc285917f084250642e58401254e50a2074c01d0dd206ac074822582962542074c01d02b20724026800d0356000414782812b8a03bc7db817b0f3d003600e81df0dd2056400681cb00de3422006c01d03be1ba40ac81ab000208943c38381070a18b438f828f029625443a48e2b2e1e070c1ce81fd01d202841568efd00190a3e0ef8385070201943c386e9052a0a3c04a839c851f056414081c927c6034c1b3426b8b4a431a112c1ab044909863d3803e844b3ed4168904c8357000400e81ab0eb604da0fec56d0c9207c209bd0ef0a8101d60fe813701ca3bac03a822504d6069c7028e1b09024932112cebd1dc239bc7128ee2835700740ac8001035609846fd82250cd218ac00e88b10aa2054445686a903e1098600e8159044a00742a888b104c10896000801d0eb6155411286e905ad08962a885550002007431581590dd222b414081c90a06052c35486ab1792054c0ba41cd84d2091a0d5c555051e000400e81ab116215441b581cd044a14221b5c051024106ae000801d2dfe19240ac81aa844b3ffc315822522ed0a3e00e8159051d0d6e85e90d0851f1554147433f8dd24d12147c001003a46ec7ff81ab11621544281805322ee04840e641ab800218ac7ff801d039253640d585510a050a2687b901d20f9059e06f80ed1d3101d60b38074850b107420a907283e31ba40ef88a8839b18ac76e846c81931e6c19f407582c23af2000c01d000201d42ab95f080eb000400e82852c7203248b7954f00ea07c41c2871f070245c430286012c16444c458828f0a2e1464b32835b039a0a5c0e193632b4a0a221adc001003a0a14b1c80c922de553c03a81f1070a1c7c8b884490c0a582c25f870906b6013461f435b80ea000400e82852c7203248b7954f03e20e048b89113070a22c4147960b2cca146428b871f0c0a180430685f9051237343868f2285130a248c4428f800257c400e41f1a2e217e48b78f010aae06ccb57875c80eb000400e828522de45c4302860d0bf222c425f80c9280214d483e89a300ee01d41ab875d051e404c4cd8737064207c434a925a851f032400e8001050a22c43ae91710c0a5004b0584bf08921c2438f8c3e851312fc38484f729d649bc01c833510c10a1600090ef0039000e14a82a70c1d000600195450001091e0188c832bb907ee8269019048224e477c90191d36420c83f803702d203b402281c682db140c0298c8682a70fdc06a848d04d20a120a8c6950d361412093c0e1003312046ef40018002000c0ee81db0aae0064064801d0eba056437488ad0d361abca2d893b05fa031c0db80439c9a049c7bc40018006155c00e819f0a06014c0a883f11a0208c40ee86e903b622b435782fd037a0e2c26081df0702054c4c080c90eba1c8c38f81d30032137c021834929ca22845ff82512b0e39d479695a3092e0b6c31d800106d6004a021c0030aae0074281805307e2340411883fd03ba1ba40ed88ad0d5e0bf40de838b0982077c1f080c900320d0c11482211fc20a2412391d9050a0d6cad183cf05b6004c1918aa100863dac813818f1771010e021818f15cd05460fd800303ba067c00e86e903b6155c45686af05fa06f41c584c103be140c02980c90eba1c8c38f815303a6006426f828f29ca36d44508bff06ae0944ac384012b4639d42d5823105b618ec0a8816d00030de40008f6a86f357d41bc8f310b76123c86c4379981e063c5b6416d8eba0cb40b6836b8da6128a196d0c91e2a134485340019f023c9c73f8f851f0e03b40b1800083f7000c0ee819f003a1ba40ed8557115a1abc17e81bd0716077c1c0850301921d7438f815306920d0c1108fe105120c3c9a2807f045e45dc2049159004e07b41b5832d03f50d6e568832315ad0cb61a480030aae007428183e101921d7400c84df065a0d6c7b58f39091e40e21adc34906b60d2c582432d865a58ac1adc043031e2b9c1918aec865b2a84b7e83239a9a478c36c93a280873e047938e7f1f0e03b4023804300031204000430f80a60fd41158d0085432f1420d90d8851f3cf482f8f711dde418c02380431156040c01b841924da1e8c7d2917729e238dc2e3823129d240220a9c003036600742ab81b703ba076c374815284c3140c0298120831b0b3400e41878c6e18d4b1140838832103486040038032032400e855b27ea145c28c80031e0225449518fad031a0ad490f81870eba1c7c7fb837d052e01bcb878e0d039a0e2c0e081c31c560374374839d003e020c42e83d726c656944f8824504c20a3c65b94ed1cea254c3c895a91d090a3e7d6841b01ba1d740b6809b0dea231c70f8045000109867d684811d09073690f835b0039063600c801d0ab6000ca7e93f512a23c0428c851706f21c1438f8723031a070c1b480fb0702358403481cd065a327430188a8839b25447808369038603ec6b08069070209d403781c10e46381c3a48fad003a061c715839f0dd20e7404180a110ba0ab479183d7048e27c437a8fc31aae380a0c6c01d0032156c9fa80031e020de44a881590dd2077c250839c8073) (q (ReplayFast.packedGroup 6 0x419c3978d01052a0a8c14e869d2e7208c4246925b29e23a2c25580e521a6371404cc0db013103967638eb481b7106c20990ba81830734032863708ea36c40ee81df0dd2056438284df0a120544282805307e2054c98e93c30d5e4d0468083371a860a8c1b3925b0462093425581c705b6030406d8d711ca2399408081aa81b7026478b90ab1f0609248664099866e3d6493a400380de07740ed801d0dd205640a58001001a11740ef80030132145c2a9930d211a35d4772859b1ba21a74b9c919724b60f84745838b04420c3c76c867b1fda2f3c050c323178d0266000801d0dd205640a5800313fa044c03781df001a137c0a88503035e141498e81bd0d5e1304aea925b1c5e0c3ca9f840125c601fc2048321045e15645cf81f301160e0439682ad2a9a195c05080c10132036c0708e0a81833a0c75a40a1847a09147fa4099866e485c93a87a90902051473d4003803a1ba40ac814b130201bc000800d08ba077c38280030a2e154c9868d9d211a0e042cd829d0d3a2ff4b9c925b1d16240c187867b0caa01d2001c1dd08ba1ba40ac870502a2140c282931d0d5e1aac26080c127d2496c04c863727860c3c001829d006a1952037c01d0dd205640a58001001a077c38284df014203a40378d090386039497785612cca045c038926307021cac730891301ba08b208bc1df2e1e1ba43c594012852045c03b8cb7045e496a072c00101d2007437481590142077c0378d090386052c715800d0e0a137c0fd807124c60e0429f872b00ca1584b328e6101ba07f4072822d0071039606e8e6101ca2f2c7148e5d028a51746b441fb803a02840ef80e92e1e01bc3748159000200343828095033e1e2c0b68065022e130c28b851924b6142c20085a7045656dc07b80bd0896000c87440e9803a1ba40ac814b001a00040e480e903f506ae61c8f59035640da116c1fd04ea08b40388e2b03860cd419b8257052e399c1cf8f0a84af38646a882fa83fb3c447e441fb800200740a58ddc839b579c9f48029263a14fc31a884f0d9225da0cfd2ef2c45063634e869b0d2a45840e89739023603540e6848c81d327cc49f40a1801a00042c640358cf619e42118649080100360cf801d059a00d400681db003a000484680f90aa6140c6e39654801b0074166800d1c56028401a8001003a137c0fd80712b4e03dc84680711d9a3eec7a48eff1fde109c02388ab047a420483a87a901d61e12050c18d03fa00d414480f9003a00042a9850300a602841f88d0104ae5bdc9418901036a3b0c2a040a1803a0a242a980e9003a028414485530a0600d400084df051e102420f8291a10e3bfc7a490751efa1344247428f8aa6140c02980f903b6340476c825723760cfa144c00d003a00d4166801d0002195c26f807101ee098e038908d1dfe3eec7668f49115650a421387a9089a41d48408831082603ac257400d801a00720fdc1fb045a5c348284035803a0b3401a41c79de24194830905d1d0613447ac81c6806b00740ac803483fb00048464035800242340fe801d0002137c2a982632a8a00d404581b520a2407c7a490871dfe42047ac824101fe10640b042638aa603a42a9850300a607741448541089a06bc1c581bd211e3a7484084810789092626895f4845b3d447d54225ab8a4b54a6c400d801a4fd4a1541fd8002063487441fba55a3eaa0d5c0df1d5505860b08c38833b2e042a38b6282cf39444558e6481cb3f4c76a8fcd1d0e3cbc5e58f3280eb0a9c04b8003076e00c2006c69b0d521a8c355925e8003003403a8c57003a003403a815912aa0004337866b0266003403a801d01ca0002099c6e902a257c428286a90d5607c2072c25502b219bc33890b503964ff490f8db502f61ba4925917f009a140c28293450d521aac0a94075803a01d4072855701d306dc0d740e580ea0004006866f0cd6007407281590dd2077c6b680e9033a1e1c1c2942d0e3e0e7425f960b132230fa074c01d03be1ba40ac80e500ea000400680f7287a50a404a82c32cd60684b8784c302da142c28c881c81cb00740ac855100ea0004006866f0cd600740a886e903be35b4af888ad0d5222a203ac001001a19bc00e807501ca03e42ab81590dd2077c6b681af0a0614140de86af24b6092498c80e90eb6076c18783851c6e53b423381ed2bc103a600680f90492155c00e81590dd21414354850300a6074c000866f0cd61b2ca57844d1a0210245468e9b20fe0a447bc40e580ea00743748225003a1ba48b78001051e052c7db40758aaa0004006866f0cd6007405081df06b605646b686e900ea1aa42a8850480eb03dc03a40a1803a1ba40a54075826652ba006c001003a06ac374800d097e57c48c4911322e245bcb0589910842100422489a30b9633d4116917f1209003600e86e902b2003403a80a10aae05fc28286af1e0647aa050c01d001a01d43748557057901d6006801d0dd2056400081bd00ea53942ab924b29ca36d40fe4075803a00040ef80e9003a000400680a1037a06dc37481590356137c0a5855703b60774072850302ce01d418781fb00fe09340fed539268907ee71b81fa814306f40ac80a129ca155c92588ad0a0613046da9539080102860ef80a101d31d6c1c240a181ea06f437481590aae22b428181510d521abc35584c124b6098c1878027218e08bca9c807f0801) (ReplayFast.packedGroup 6 0x2314a6c805d01ca30e467384d1195902fe0248d1b00920b1c27680fd1b5a045c3568095017e0c7c146820f0bea17f433b84ed0d421d743a981cd0a8202f40e186ab0d42141400283bf0ada15bc779840708560d54adb41cd8d3232ba05fc60729ea02fa08bc6ab0d421414126856d0ade0cec2da8d1b0ada15ac2e8865700ae095c00295432b5a0bcc03c9429089a045c25788450f3a1e9c0a18ce7045a32b20c8cd851f8e06420e2c56b0ada306205fd4191175012602480639bf61a6465785408093018c9bf8049017e3f42024c171043a21e40e281c929b2113435586a10a0a07ec114828904ae001401d85fd0d5a1a9c2b6856f0d3211d496e833b258e01fc8eb80490ed6401c3e587a31a42338c6eb8d0b1fcd071635586a10d5a1a64446821680c7181c356806314ee5c3414e838906e60b1c195831c80c7158435086ab0d5a1a6412482cd040622342a0844d0d5a080c2fe86070bea3d841bb82d70cae19dc3ac81cd054608a40e286ad0d321aac350888d0512093412b800500763bcc7ae8267192e140403182631042278c2578a1285af181c356837707261d72166c2490d421ab41638d0506810926144824d0ac2095c00283bf0d4217f435585f50ada15c42b781f5059a080c276850501fa0b5c22682490cae19dc3ac954306760bcc5068117095e20843e180a903b1092635586a1040614142b881f50bfa15ac2b685d10eba1d4c1b481c300e633b43e4804904910b5e1018257000a00ec35085fd0d561a9c2b6856f0d325714a1496231de601e403b84010fce0c9453c85b5288234c461c8cb519ce13443be42cd8bfa18142b585f50ada0b1c166867705a356b4211832b0922329a166c6a10bfa1d741958752858f1ab4355811b062a0722161c2551bd90af62fe856b0bea15b433c8506855b001469b85751b510636146818c843b15ac2b882a306220872153c0051a5a378c6a38ccf1a1e365c11e858b2b29063630385f5055a00141df856b03190a46501854913d10a3e88d8c7c80131344004428d800a0efc2fa857104a2560a144c0af1a4203b468a41919a6e06446a742859b4236a453d8cb8849337641268257000a00eca8b8249135908a611490b3047634d20fdccb103f5098e6948d7b1b25095e0028413082a375a126c8272ab1092600283bf1389091e0be80f7053a0aca117cd292422332a116c4d1025908ae6498c950346323a114d0b31ac5085e46a80650a8107ee691816319a50126024804719ad07d61518216839b1ab42b585710dd63dfa08bc00519c6372c6eb81171981071e1cf8d908363341c64281a7198d06ae0108067026906362c78fbf1455059e76b970080d301ac03487e682b734b466781a30352343cb868c8a82a7281c55c414b8b4217420a2c07f058d045ea3c87a10931044e9f2847281d344841a040e5800a02048eb815b192e23c469d8dd2814b54246924097867a52ec117408b881a0fac03ad339095901be335828c808319242ea400d9f2a3b8c0d18f6880071ba41a14001800601bc0bf83490002007400695bb1b6a506490f835702b2077c22e8bff00d2544433d804100ea022c2cd83810d3a1acc0a88729193a47ac2868603071606dc9be8fed15fe353406d408b8002423403ac041003a0004037800302fe36d490f81590dd250645ff951106ae09440ef800d0aa622b435791eb036e06f4045872d07020ab432c80a504d205b2020c01d000201bc001817f1b6a50645ff951103be00341c2908d0aa622b4357808b036e47aa006c01d000201bc001817f2b76487c0ac80e5001a19ec6ce835704a21c14a8880f51b6a2ffc0348041130211740ef8349211a166c1c0869d0d660544b9c829523d614340fa838b00ea18ec70980db15fd0036037800302fe56ec2a9801d0dd236d40ac80e50a7e3c7c16d951106ae094425595c50462487c00084df001a39447738e6502ce057407f87ad187220cc7ac82f52199003600e800302b201bc0bf921f01ea36d45ff835700d2094402080e50a7e57140e8838b0002003403287050c6e578c04b863b2b7619ec22e80a703a60d241d28817102a1ecc87581b11d460bba072c01d000601bc0bf835704a2544400081df2b760e14072908c8083077c07a81b7012a50a42c18041005a1842072c1df0dd2056426f85532be2054428183011f3253c48438285052101be000806f0abd036e36994bd0ded01be07287050006036c0c1801d0a2e14ec29f941906ae05640ef806901d201bc396872b0702019464e860304d209b40f88c832b82072a037c01d0002000c03780da81d3571478e40e5803a000c0ef838501b60004037c1592832518c4aa84df27ea4204131806f203d036e0008560808322c402081a08183025404cc1590dd2077caf8970f02d901be32e9090801b4fa431a93e922864c7429f8029087e1b24858855880070034000801d03be01bc00181b7035e465c2a9869d0b361cca001c06f03ba076c00e86e902b2052c000800d03be1c1400184750182044c07280db0a2e154c80b8b9f261a36748468d751a020e042cd87291c5e08c434e818d2e72496c0de8e8b1db23fb404c40db803a000400686e902b2052c0378003018226040ef8509035e141402983f1011606f46808381088a08a412340c188ea1ba40ac8705039a18dc03280c10a2e154c80b930d211a))) (q (ReplayFast.packedGroup 6 0x2162a289ae80f702a4035c1370ac1019e5e684e100cd01a61f280678daa18f4b4a4065abe202a202bc057008a1582031c01313f1015e2a0856100ae57c4039405d93c227ac4ef880913a1015e2b4875c8093593c55840458eba1ce400ec0131359006e31f864713d1005e4d389a5135e13744dc4009802627ea003c40f07dd00160048005077e01146f980070cfe005a003c0070aae006a00bc009002e321400e80091b4a21e4a97401d8012379c0028cc709a201242288dda802f001c7a5801d002d01160048005077e015c33f804480af15b42b585d1000e155c2149020808b15b42b585d10cae001c00480051bce105400e8c851bb6114407384af108a210c411925d008a220cae98cc7010e554c6834045801215b42b585d1003a00146f38415000e00ec02294732a8a042467495891b4a21e41888d91047a3502022c0091bce001466381b109a205a400486990ada15ac2e885290ade2ea45d38bad0d6e186c38888d9112e01141f0833b09b248f40f040458012379c00380051b9e0eb426781b318f1007600495c5194201146f380071e96331c0b4800527d209d420a8657007636946a182a31aee0d3c6a0823b0581001e0038009000a0efc33f856d0ad61a6429485d11bb637c46f9801d08a23214ae28ca11de61204476856b0ada2fcc2db8bf4803b15b42b58bbf178216cc5e34007801200141df867f003a15b42b78d251bb602bc02b8df300ba5c7421080070802137c67484751de6057c03181d92b8a3f64adc80a480c7057c0028413015e1f041b688310b8612b202ec0091be218146f980051bb617f42fa8dcf09220eb423d805d0cae19dc04585952236356a02ec0091bb611ec6f98005077e19fc286856b0ada58ec02e8bbf182e0f245e68bf280bb00141d6856b011616cc5fa4057801215ac2b68339085235dcad681c6809315ac2b69518803b00242ad40178ada15ac2e88009000a379c6f98cc709a2005a00dcdf50013006c2a9801b001215544e1806900a60144027856d0b6a125200dc5fd00120134302805309361aac350899100d2013c2b5856d003615442da8985130e25c42d989e68037002435586a11322019c035851b0ac1002600285fd0ad617d42b680090aa200746fd801b00ae0ce433980491bfd015e2a885531b5a21e4a79401b803a17f400485510aa617d400d83390ce6015c17b95348093378c64588ed08a2012202bc5510672154c2fe85f50ce6056ca9a401b803a17f400485510aa617d4a30801b017d007600e80090aa236b200ec0090aa2154c00e8879048e53ca00ec5510bfa1ab42fa801d1a860a7419c853f0ce6059c1c4401d8aa2154c2b8801d03ea53ca00ec5510bfa17d4a30856d0ad6174466e80bf0aa60074ad08ef300ae01740cf82030cc2073a00ec5510ada15ac2fe85f528c2174466e8005077e34fc2a9828900390176509822f090208aa02bc56d0ad6174400283bf0b1e2fd200ec56d0ad61744002803b077e1a8435586ad0d3209d46968ccf1b0237fc2c78d4702ca08fc4cb82c0802f15ac2b68c17038900262fa86990012019429f80570aaa4fa4398805d002e0b0c48e40178bea1a64398806527d217f4350874b000a0efc355856d0ade00740d98017036a16f428280551de6274c20386751fe500762fe86a10e96078403293e90c0e1ab400e806319fe16f41bb89d313920e343184063a7d2181c3568cff03720ddc63d815500e500762fe86a10bea1a6403293e90d561ab43538505190203c400e80e5054a02fa00ec06527d20174042801c80af00240328005077e1ab42b585f50ada15c403185610eb61c942e8811702e2015ca17954f2aaa01ecac1831880af015c2b6856b0ba209dc5078deb1a5637e46778d0d09ca561208bc56d0ad6174417b8284817f15ac2b685d12a6902163568ed727f9018e29d853f00ca17f42fa82172c46271c063807900ee1f9c33b85610e4a42fc14240098012018a02ec5fd0ad617d42b68679057a17440c6400980ba00242aa8dac80bb00242fe85550d421d2c30286ab0c0e021402e82030a6e150408b829d017e039208bc1bb06e502fe05d8c6d02aa02a2042c0f50aaa05e443c82b3053a0af202ec6ab0d4214142fe874b00ba5c3405480e480bb1aac35085050bfa1d2c12b80050d5a15b42b7811b062a3bcc20385b500ba021464f8c91191e02a407f84d12b19017600283bf1a962f4a004c00900c501265df8bc0801300240b8856100124dfc024805d017e35b407b856b0ae215b467e86ab0d42141400283bf0c0e1ab42b782552d4210ac8c68407118a3bcc1a381ef2b8902fe024800926fe017430385f50556463c68d405dab420722004c0490d421aac356856b0ada15c434c80bf040642fc08b888d0a8211340048cfd28160c7c4e78d85055a2702004c203217e346c144820304ae00142fe85f5065e064433b805d141e37ac6958ccd001234320c8c2030bfa18142b5856d05a1045e3568203217e15ac2b880e528160c7c2d8838308460a3caa182a681cb00142fe856b0bea15b433c85d1141e33746f58ccd09a227da05fc24d0092095c303856b0bea15b42b88057058e13b407e8dad017e502cba0943d089a09d40c886ad0ad615c4a05831f01ee15b467e86ab0d42141402b8257000a00ec2fe86050c0e1a9c34c82551b6a4b1c24885b5231a) (q (ReplayFast.packedGroup 6 0x4ed41bf875b020e448c02a88ad02b2019437482e109861304281838b0322059c0a0965b07ba0f84b9e803105b609b40cc81c902420abc06e82b527a650bc2c3803d214638bc4a680c90652151c73a809b200e32dc11c8bbf014101f602480010046002429f853b0e0a01f402a85610e421d6c39281590dd20b84281816702820b240ba81c92b8a04ca03ec0490002002429f8d5906f62ac403e81070592022c099c19b21c5022e0c2808b03be2ab2045d023156901f600080091ab20532024c009031201f402480550002002429f853b0e0a04e431b93b506fe056437482e10322059c0b6826d033207240c281330c76022c0094199ab8a551c1574139809201540008023001214fc29d87050ac21c84392815900ca1ba4170850302ce050416495d502ea04e40e44175abaa5c3c0ba82192b0651640ff407d801201f40c4c75b0ac101f602480090a7e14ec2b087210e4a01f402a80010e0a06240ac86e905c207240c8816702da5714aa3826d055d062602a818503122b5a03ec53b0a7e1c9403e80550e0a0b240ac80650a060724aea8139ab8a42f409c81eb07a501f60c2807d00aa0626ba3808b8da622b403284b1071654acab5407d984e299416c8b728093000401180090a7e0b8c6ac837b038a12d40a687210026022cb27804906ea0dc40d28803059201f413286030c1a0e2c20c90e31c0e05c435c850f04f6066425688450f4e073447288e310a2472426d959708a2062401f8e1a839b0dc41c591e303ca337c57b4199a96e391c75f8fb928b21242045c001004606140ca81990e4e565c0fb87710afa23a40e6827b011608549a7968b15e1022eacb8871107215f400081cf15e22b7c5628a2f062e0ef41df808a839f565c3b888e910e21f9400082e31d5e0e2c1b7825b03be441c51341cdab2e21bc434885106ca0d7457841c7872245aa0e2c0090a7e00046ac837b038a47140008ab103be0b246048a591f724bda0e2c43105d62b5a0a6c37b276a52e49ef814d0592555487441878b7623f20a6cecd030e01c2065c28301960532037c14900010016002806e836300140f84039800a00e20cfc00508bd06460028fda831b00148344175800a22a20b7c0050515059e0028d5e82b700141e84157800a25020a4c00502910556002827c828300141fd413f800a5c2a09cc0052cf104de00292ce82630014abd411b800a4f8a08cc0050999045e002830c822b001424640bf800a570204cc00509fd0216002947c80d70014a3f4067800a118202bc00522d90116002860e8037001435840098036015c00485391361002600480570ac21d64022400980ae26e402b801b0a7200244d680bf010a019c2a389aa80cf026425a806b0c8e019a042c115010a4e4c36989b50c861a144d34115896a4d4a033c067119902fe02b867c81331b4c4f1934a8013015c004406ba6a627b202bc06b00ae006c29c85610e72004c566406b80ae006c29c806b013200142268001072a0b8c2b087eb269e1d6437181df245e0b2c8fb944302324b2416484c9005e15dc1dc83b501d21744b1d81bf208a40ec81a9029205e3764aaf406b80ae006c29c806b013301cc1cb806480d70014371873907261584acf91f7030a4f6c468886b00020b2c25885270866018e0098aba80af006c29c806315d6018c02b80a9003614e42b081df013201ac369972d158d02663ae92a71ff60262035c8e32392442c05f818f00d502fe5b8941f16c901ae1c6836280c7015c054801b0a7201ac05f86b500c61c4c46890eb0da62afc3238067233d03960ab816c817f02a402b806b03be206c0198a9680d702a400d85390ac21d747fd92a700d6026600080d505ce1ba403288ad02b232240f782730ec101ae0028a7507e23fec326862b08721c2c8ef860f2c4e05d413782710eaa00047ee82e70062008c0ca890b02623e8c3e2808080cf0e2c032c21f23e9018e0ef80a880af015c6c3856080af02a400d85390ac243f49ed88d110d6015c09f843303be22b42588527031e0fb202bc0010eba4a9c7fd80d505ce1ba404c88ad191247d43b081f303de277200dc057077e019400d87390a8257542b080630eb202fc38a88d91072004c331811a8037015c2a095d500d6015c0328541022e0024aea83bf003614b40338a0513f227ac08a87e880cf26b403388e511c621443b691dd0fd22752033c6d300ce272c4f086472465019e3f4885111ae4f6a00dc01b13b628144fc8a190fd2214c42a883911921fe43ff89eb0b5e16dc6268a1480371b4c05f871511b2235c4688839112e214487580670036046c14887e901c9019e3698443092218ec328873d00ce1fa44d7406793ee27bc03389f48037006c39e88e711c620e43b6811b026e276c4f587f9143104de05f87188237274c4fb87f913bd045e661854081cb27543fc89e0817f185431089d8815f17ec301867280cb015c03285412baa159c2b4807280cb01942a040a5831e0502045c0ad1a0501f6b7d8b4280f7596c1ee405d827204ec016805c80d71ba4a68405d80fa0f5a02bc05d00ae1d642b0405d80d6150403d8057001226e44d6808b00ba27540b789d080bb26bc8ee88d121d6235c43486d3235a017428781e921e216bc4f2909d1379022e29683e113521b4c4d791dd11ae21a442d88510966143c3da90f104fe13ba004c0090ac1) (ReplayFast.packedGroup 6 0x3e7c82380071e7600447b681c1289e005c014c073015245ac000401182ca068c113400f800e3cec027850d0012411c00784e1206205c40038f3b03663db481b8419208e05cc2868ee9006e05a408080111c7e03d40dc83371d263d642408ddf0f221e743bd8231005238dcb83812a802300dc0038f3b03663db4823903702e63b240d381dd03720cdc74984811bbe57343c8902b0ef608c471b400f800e3cec027850d001206cc7b68011000e3cec027850d001240dc20c904703720cdc7498f59090202340f380cd0f221e543ce88651042204c256854f0c2e18fc0078ee9006e05a43bd8515011e1ae436985c3069a459a008c0071e76013c2868009206e1064823801103723a4c24081b31eda079c22695e3004a51cc0144011800e3cec027850d0012003c0d982a8801f0254003d0370022003c003904303560022008c0111d26003c0038f9f2b7205f48238f6d09022cbc26f84e9195640c2008c00f000e3e7c0759043009a021cad095c501de00249fa84632b7205f4b27902b208e3db400880731e561704118881d206100460039043010e003cae28463205600ec026800927ea008c6c1958b00ae03f40be80ef1f3e057c26f851709ee050cadb90310f5208c40084087809a003c00390431c7e021c06787d4810f013400780071f3e03ac0af81d90f7a497404395d3016240ac22695d52062411c2b085c10611021e0039043010e3db4067d5b90011003e0038f9f01d6057c774800f1e1e006671881d8801f3ba40038f9f01d6003c81e958f000e411c7cf8f6d0032137c2749031019e070c812839b201a060c65540cf800e411c7b68f9f01d6057c7498481019e415c0ec40cf800e006426f813d203e31140394019800e411c7cf80eb027a360c45587a910621e4c80f8019206204540678e92822b5684ae280ef0c720a540e18115270900666ea812d2b65003eb5c8007a06e003c7b681032086154c823903d09ca1064936803f0f4a1ea492e87b10f26001c7749707003238fcaf58463012657543f6401982063b2404381a72ae2064c362827506b20bcc1c0901e800f410c2a9903d208e13940078f6d020600fc3d48793206e05e40d5813b1c7e3b2400380f100323a4a003c41902c6011c272803f0f4651b411887a91062052c228902b1c6e1f44818904908f616e4003414b846256cc25790310b862f8c824413ba086154c81e800f1eda040c82384e5206e360c0bc813b004601aca398025007e1ea441788310f4a1fcc3d587cf01ea578caf582b3089a40ac9b28275290e030c7499031044a052c82492cb04020c2c7f5412d9d261134ae2400f801e410a08cc1190f15003eaa98ee9001e40ac81b8553208e40f42728419036a3a4c7ac8769115640c43d495d510621134a43400f877e554c00797070aa6410a007c1b5206e053409684131d263d6425388451082208c3c683cb001e03320a6c1b51d261204823412d889a1144b0c8e3e812b05c479d407b829201ca014c0f51dd202547b681012086411c2a99037207a00040b4841905e600a40968e350f323cec3c681b91d263d6400c4029ae0e5794231802900f6031a04ad043036a3a4c823903709023d6404a95eb2c3211347748553036640f4b838f3b02d21394670413984b22f8a099c3270a09047600085550aa6140c039811d27be02a2090c0090ab9044e08988aa820f013c95b40e3a62a228a050c44f014103761bd8000812f1f9443b809681930aec51040a18c7e186412f8d390576222448a83a30cca0e9c11e841b02d6038a00ec0090ab5005e00b89af003a26c40a480a0803b005c4d780dd0039005e47089a7293203244dd86db09d60e3434980dd1362041c00b89b4820f23844d3838d29321c3c8f185e10c42238c4d4910b057d005e06489bb0db6269c1c6949911c213ac34980dd13624eac4db827909be005c01188f50dce19240838cd5087a14e40cb862b02b620a4b12825c820f26b44d4891903d226ca064c8e129320e5ca0986e30fd655e44d589b5044626da00ec01d137623844d3949909d60e343698692803b238439c923d0dc226dc30a80c9071600743a740dd8d1603744d789ad020e5ca44dd4107935a269c47088f5266a5cd44d58643196e26d206ec8e101ba26ec57789ac81bb1a2c169869111c252641cb86e328261facabc89ab136a26dc2a183b32d4903264db949911c21c4446890eb135a5cac75789ba814326944d389ad014226c4064835f1375032647089a70e721b84009874f2ca60e2c0c2871a814326b413c867d070a147406489bb00261b843a7838b0142150484640c9935a26941af89a6814323844d389a50e2e238c16a9499116226c44d684b50bba5cac4dd86d923fa26d49c989aa80ab000402a82e113b9026e0c78f88812f24540fb868281170e446b5407d84da3ff2032c0e108fa0fa2024c547213d00f611f8fee8013002468f800d801206240048279007a002429f853b0e0a012402a88ad00ca1584390872521fa2ba400084c102b2140c1c586e905c205040b384c30046003410a8191190609b40cc81c90242326415a948515c9003616481751d8a003446a90e280930004170839106f638b4a6982f129620dc445389270592084c0eb858902e2555404b403d807a09e4004403d801200f43ab8560807b0004004853f0a761c14024807d0c6e)))) (q (q (ReplayFast.packedGroup 6 0x4840be800f1e923eec8478daf019600ec26f81352b72055401680fd1efa13dca9d958520f61ea484683e3105e56bc840907508f635a201dcfbb01960484847817d001e3d247dd8daf026a56e40aa802d01fa3df401d907b0b8213a41f1953b211a1ea4ad79081105e030c83a403b88420244b8e400f81de421ca7580ef210e420483d840d0096003c7dd80cb01aa05dc0ac8daf0a3657b42149075212200ec042951702d605948288eff066604c2042c2450472021206ac159001e03540e0944f005103be00796b8810b0214828400f82b206cc075908f037206ec0078f7d1dfe04048438e9d210203842408ddf0f221e7402b82f326f601cc09440eb8aa64232008d051046e0904122823d016a400480f90911fde004483a40e384ea05d205ad051047a02d47f740db847a414206ac1711d99032e0759080816b41446d7823704820914800901f212222f40b74085865e4002008c783077e093c6d780f9020e421c0658eff26b202d4828817f027241ec19880851e92139c008835681971e0c1278daf021e525a05ac1070692009401683bf049e04549ac94e70532420472981ed043615cca738275000202d2048c6e50a35005630f86b7071a097c32185b323c643d439f941711c60ebc442910b261615e44448361030207e404882dd002902ae35d838d06962442006c00d0ab502769ef801f10cd022632b815e80df02b4895405f80be01a6039801680bf017c552806902b62a9a034c06f152e01a402f8aa50e0a1d6c00b80010046053c15c82e12966034c489406f80d2017c552806f0a521a5404e80cb153901be54c853b04f62a72034c06900be2a9403788e70dd20222037caa3154216dc43b8c7102e6287a034c06900de2a7404ec27b153101be372805f00de2a92044c0690da6017c552972d153a01be29d80ca80d32a5c034881f154101a654b8aa31532017c5529257153a1ae4037850d0b6e14241f0941700d20e2c1a481ae80df1ae42db85650da61bcc07794df11820e2c1108b3f05a647aa02fc06f0da6017c55184df146216bc2db8aa1201e2a6499a8a9d0e1212fc02f8aa31b7620647b28a7e80df2a6455386e1024a2a5c00986e100be2a8c35a933f15425a9436a805f154616dc32086150d6a236446b889710ee21a418980ab102212fc54e405f89be48f4553805f153e005c94e88d911a249ec44b886b153201bc54b818d0c9a2a549c98439154216cc071406f954e507c0378a9c80bf022454a923d154e017c54b91cf03062a7202fd23d154e527c55086430c9a022454a8621013a1b4c35a92790e1e236446b838b112e21a437488ad0156017c2d789072d05022604e923d154e1ad44588a9d153209ec54b864d1ff6527c96e92a713ae2a841f880d50c8622b440c85190112362c76c96fe811302244ee811306920e2c06d409da47a2a9c36986b50d361aa435786a3097e2a6454e827b152e19340c48a9f293e2a84321813b152a4b7421c811b254e13f4022809d143e4d441c5834682771884b9d870f030a0e2c8fa91eb03b60774288813b0f99062625f8a9d247a2a9c54c827b152e137c2b9929d11b249ec0c48a95031b4bcc7448286831319343548439008a589a0c1c4bf0e12005c0b38000819712fc8b88017019600020bac6570576023a0b9c14f00ad05b6028816682d30d4c10780b282cf1ba40c640998132015a0afcdc1011d026604c815f0eae12da0afc657276a513c0674099955614fc0af8167013228941a28001137d026629f863501322a620b3c2f300ad057e29f86351b6e000433e415b8eae117207ac63f01e9053e1a2801f27690536b0480508297075c047401f8aaa154400e401b803e006a022c01f0089048600f8120803b007c00e407d803e01f2006c01f0019002600f8008827b007c680413b803e3e8a096c01f058904ae00f8fd6822b007c37c4113803e1842083c01f0f8d032e00f84468113007c67a4081803e0b9a031c01f1965014e00f87d080a3007c641404f803e31d2018c01f0061013600f80808043504c39c8062803f008400f892a8043005c0008021009a014c249801f009e0224028837b0195014600f8b7a8043007c00b80a9002e0144000401f820e007c2ab8053009a124c5e5891a803f013402781c9002e0004010801f03be05240d04109872a0222028c051009e1b8c1cb90c281eb1cfc4528c70818b03145fd40ef8da6520475740cf8592084400340b1831e0a6a050cd950395006e01182e70035011631c804504da083204cc61904be0b7c69c409588c63d2a047c2c9000d021e31f838d014246e2036c09923d1019618594e680af000400b401185e6044a007c10928e5001e82180071e76360c007903d0aa605c47cf9047206e3ba4075803702ca021c02b86fb1e1e06fc80f83371d260704240801109f613d427c9031081a019443d854b00da49dc28e877b287608c40a7801a80af021c007903d0aa63e7c0038f3b02e23ba40b2903701d6411c0ec87bb0f8220ac41880570a2e13e4818847b1ad23594ad983ab2055021e26f8057801e40f42a99037000e3cec0b88ee900223a4c0df86fb1f3e03ac0b281d90f8220c4043809301de015c23a94d8810f001c79d800f207a154c81b81711dd2004474981bf0df63e7c075816503b21ef492e81772bda0f3202bd5c52bca1134ade902a8023) (q (ReplayFast.packedGroup 6 0x14ec566853f155602940c7862f00ae053ca5c808500ea190c31f8647183e2f6440f838d11f2302203ac075184d0216512805f0103043405282b50c7619e203bc0130e0a0ae4a5980d312263ea203ac2bb01322b340868b72802701d4009802115ad01d60b980770eb601d45174077803e01dc746807501020e3475788e724f605cc5158f9d0d6e16ec205857901560d240fb80b3143901ee00089a680ef015c00f87231b6e017c02b875b029e01d45178057029e01d4512802100ae053c1c6801f0e4636dc03b801700ea28b40398149103e28a41a88a2280ef1ae475788e510d2239c44b851f27c208841a48055002d01d613a86d30eb601d403b8fe3010214c400b8085233e4f2c471910b126a2ba403d8a8e810b35343238ac5103e01ca040c05f00ef007c045805680eb007c03a8e8d00ee0dec02b4077803e01d474682bb0c7e01e475788e700ee097c02f4079871a017a03ac07900ea16ec07a805e80eb01e402b86190c7e1bfc00f808100ea3abc47388e311d61f9443b910b0ee6017c69c825f113a021c053842d053e259a03ac275003e1c141c5838d16a2005c03981670292130c03a4081889e017a03cc75b003e015c15d827505920dec80c40778c32025a03ac159014201642ab81db03ba0d4c2818fe91c6e119a034c20b14dd018e010875c807b01d4ae74021804201a4371922f072e1faca098021003e1c1c3778159007a155c0ee8503035e0544031806d01d2027cb8781d0807b056401e91f480430e4c03b81db03ba47dc0d980210dc60ba417e402180ee47dc0da81b328260e4c3f5801f05c61b8c07481df005e101c062802080ef015c0ef8077003a1d641c987eb2826007c0978405018a234a03bc7590eae0e4cb01801f0ab64d3cad082c90ad2061438386e329260f040aa94550962005c3a492c903ae3a9c0cd4045800201cc0228195013a02a201ec03d0141000e001806f86a60d540264065870e003a031c6af0265017606e807280b7009401586e901c901660ac874d000101064e380c72c8a19ec03c80770081011e1a2805b00461cbc31496cd06f60164520801725c22d4c05685f300e6481c5c790df1cd23a540234059802e4b841a2805d00b20e34031825f1a7a202c3b886d32796179c79b8aab015a58c404d4063868a016c011872f0c5228ba02cc05b002e008c39786290be65b341bd834500c6016453e406380ba016c00b80230e5e18a42f996cd06f64b84986870500e6481c5e78c5f02ce10c42588c2718de4604b60405d80b6005c011872f0c5217e4b66837b25c201745dd917100e5017602d80230e5e18a42fc92e1261a1c1402e9171188e059cacd92e715990176b66837b00d1016e98683452d9a0dec00b805b00e6008c39785f3240e17e48b8805d00c24b84037406194e628ac521818f28ee299202ec05b068a4c3402e838d089e28ac119882c80bb5b341bd805e80b74b841a280c900461cbc314808e80b3481c03940538336001a025d4ab0cf5011e4c6819c808b062c084403f8d52011201ec2ed005604440744037a69a067a00dc0810036064402840198dd20552008c69f0d521412007c037001e032c7dd400f806e003c74e80e12101003e01b805b01b20064843800f1e92004401e81b501263df488e908d2bca4d64247403d806e394c0739080806f003c01b8019223900de00c9087001e3d240088eff01fe012c93680370462014c00b804b007a211400c800f00224d64846800902fe423c840803f1d3a03c471b81b5023900fe00c908700223bfc0078f490ed2521ca12907a806f012c00c9087001e3d240088eff01fe057401b80470ed61e8c01f40538096003c7a480111dfe03fc01b905102c20064843800f1e92004477f815d016a4d6417c404b8032421c20c9080807b003c7a48011165a3bfa00cc00f1e92004477f815d01d63eec0658019007a012c83d403d81d60044847908100e200f40308fbb0196003c7a48eff01fe057423d84e91baa050c74e87a92b8a20c4149404b802203ac7668071007a1084025877701ee018c06d8fee809700f40758fbb000e250c87482350652400201ec0eb1f76032c0078f4900223bfc0ae8037008e00f474e90810096423c3bd848124c100f601e9081009703ac7dd80cb001e3d240088eff02ba1034209907b20ea0ec400c80eb002201c4ad7908c807b03ac7dd80cb001e3d240088eff02ba00dc02395170ed601c476687a32b4200040e188ab269e137c039403b81c255f2008d081007602147be801101b203c474e803d0f521e4cabe403d810a3df401e9087001e3d240b18eda807b03ac01d4011807603ac8438419001e3d24023801102c600f4729946d0f46021476d8f7c807b004401d908d210e003c7a48163010a3df4081809520ea00f474e87f52b0100f60428065007656840de93f300d100468469087007605e411880590022394c04a9075007a1134025909117c641ecaaf908e809709140259050807b3d2c01d4011846200ec0bc8011089a114483a805d016a014c185803d2121004602c90870832003c7a480851efa040c00884af223a0984422401180b2421c0078f49010a3df4081803b02f2423c88e803f0b861ea4a3990911062004409c95b320f50216aa9803a80cb00ec6d79473021e059caa2404b848608fc11c901f1fde400414c80648077) (ReplayFast.packedGroup 6 0x1e00380a8808f001c1724045800e3d82020c00700c500ee00383868063001c57e4005800a5a02014c0070a81002e00381bd037607740db817f0aaa155c01d8029006239fc7c28f271f0e038424084e500c6195c005403b83ba05fc2aa8557219200ec2048bc504b2013201dc0070aae155486481bb1ea6058c0db8f810206433c27281430f521e4c0de8ea9011a07740bf8e3500c641fc43c832d007611d4062917729e238dc12a91b48077572c0668e5f01be24248194031800e06f40dd81dd02fe15542ab8029008200ec0188e791d62040c0b184e50286018c74d87a90cae20c425284ad089a03b40738e911a86382201dc55502fe07740de80470aae01040dd804502c6040c6e1803a808f001c2aa81bb037a01140bf81dd018a04e423a8557008200a47588e3500c63a6c43c8e7109a23a8471b932522ee092c8dd403b8f2200ea017c007005d011673c84811ead00c600380e10062377a020c0070052435c756812709020384018c795104212b4017c65700c500a604181390541002e0b184ad108a21043d3878d0015009e28b83f12e2206e42814019800e0192009c3b70061003e136826902d9002601780270035001e009944f00ae001c00b400380060132003c013001e18a46ac8061008e053c025870500e6006400481dd00f20ae400380450091001e0098047003200240ee800f0c52053cb71800700823564039865700c21c1403c82b9008a426472b909b0832039c25688410f1a572c74f81b5005101160ee81bb282a140c0b3805b007a0ee40a28034807b077409e8003878e000a014c1bd01ae1e2478440198026011c0078d5900e618a401187310aa600640258061001e3564009804700e618a4b71800711f6154c26f814f0082195c38295b90052398432781fd002a38ec2a38413075a00f2014c02305c200e200ace5d1f99003e0308013008e5b8c0a7804b000e00542a988fb00ea005c1648053086200a4369800f06f63f8c00c8185273a011200cc70520823f5400c8ddc808b588cadc8e071cc207f48cd841308a2070c0e084ad1c663884705884103aa4572007c013001d00a600b80750026011c00a855300c25b8c0a7804b0a3a01cc02e8029008a52e404e8ab10386562c48081ad1ae5014e164801300a501d600b8013008e00542a996e3029e01d41bd809d156256e4038407580be004cb71814f011201841c680150a1a053c003844f105a28aa00ac0610026011cb71814f009600240e98017002a01d41c6818f010a0d8c91a912f11d620548d083a70d1255ac06440758026011c004807b00bd005603a80170026011c004807b00e6074c03096e3029e012c5518a2f071a137c12f8077155625a44b59003173a207c00a8bc680eb004c023800900f6005c0e980612dc6053c0258007145601d45e08077170d01ee009916b036e027203bc38d016101d60a780071456004c0714061802e018403a8d5900bd01d603a8061029e012c003807714862dcc5c58b8f015a061a03bc013008e5b8c0a7916b06f6027455881b700120b2410895b90b1101d603080132dc6071c5ab40618026053c06780132dc6053c0308a4d04be2aac1ac804b031e008c170807702a61b445d040618096004c0a780610c520204519406186b2053c025851d000e01d40308a7c80eb10c416c8c2718be078cb42404b8026012c29d804700ad012e025800700261c146258075170a282c000807305e6008c0a796e309be5b5c5de812304be2b3441d83c900f6315431480410dd2056408b83d91c22396470e811f0a9a50740a3407b8d860f2450582bb093e59445f887e3103e212c3e98c5080eb012c03a80011415012e025805700eb004c082814f2dc645ac1bd809d156235640ca81b7003a005c16481d72b161622025c0570096191c3218013008e14ec00b807300d32b9c40f8abe8097004c02b80470a762b34b71814f05e6012c1c680070da61ae48cf88e711ca238c475927b10721f9443b885110d2442c3b980690c52010403a86f30a1a00240e983a7056a19e4324807b04be005c5728949155d01d635c80130b5e02bc849867b1a220ad41d383a30a5e1bc403a807b94565b9c9798a6c80eb097c4448361060642b2034c6b9071a01d4034825f06c21a448cc807b188e26545048bbb079216fc056892f2c5213542f2845480f71dfc00b407580ea3e747628c7280eb311c9788bba809701ec0038013008e053cb71853b147e2d3c5668b7f00962e0415d90108097273451f8b4f015a2b345bf83c9002618a40208e5b07be5584025400780264c3400388f3002e18bc02b94b90a7e44d4382807302ce130436683050a220152003c0070026015c0a780ce800f021c03a80170026015c31794b9029e4c3429f82c90116023c003819b0cb6017a047c08b0026015c0a782c9010e01d400b862f29724c3429f8fe3000e066c15b805e8117004c02b814f05924c3429d808a810f004c02b814f261a14ec043814a8117075c003408780ae053c5198057029e28bc00980570c5e52e402f801300ae053c986853f010e0226064808e810f005c0c78075096a5b04042c77111d221d491a863f222d01d600b801300ae18bca5c814f261a14ec29f8aab159a021403a808914c101d6009862f261a015c0a794b9002e14fc555853b159a021403a80e316dd01d600b8013261a))) (q (ReplayFast.packedGroup 5 0xc050801d1f26012c06880b701b2137c2af80291cc2193c00a844d011256cc7a78e2910fa211200ec021000e000400d81670986056402982e10a2e00f428c8003001200ec15182970412014406880fa803700040048021000e014c01d801902b21ba417086a90022142c00d831d008a277414b820f00c2022c023826a8037008400381590022145c000800900a600ec00c803100ae01bc6688d2f035237dc00d8c8c803309d40ac86e909be0b8401182f306220c1c04689dd003200440be8517026a00b401580fd04d6568c6e48cf31a9236647008147047a15d43d587cf040900660aa806b0241002600082e1003a0c6c1aa80230062008400380530dd2002428b805700de00647db8f011b4e046200cc001063e0c6c1288031000e015c00c851700461544014807100ea3a0407b80b9208201942ff813e803300bc038908d0032006e05e80288013008400381590dd2014c018800105c2007418f805b115a004428184c1006600bc00c82150012006ca7885590052013c31c80bb08d900ce010800702b2140c008805300620004170801d063e0c6c1288355004600340ee805d1c6e020401985f300ee01d410c803700525c3c02140338042001c0ac850300020b8400e831f063609441aa800d03ba38dc01181590a060944010800d027a0fd41f881dd00ba22b42608011006214440368033001600d42ac8207053211ac01440338016017a00ec021000e00cc02d9473003900ce0198021000e1ba40ac808d02aa05f42fb85ff026a00ac024804104d6017c2a88da68093008400386e902aa17fc2fb95b90a2e00cc0ac800100ae01bc6d381c901e601e2019c021000e1ba40ac808d00a60004170802f003205a401980b302820d542fb860b0022012415880f7103900ce0178021000e1ba40ac808d00660104288881f061e0484adc828107c5023628181570a15022e7138054811300543278e871e5e3d7c76a405d82fe04e2018c02100ba005a002c0050061021eb408030806b00d40184037806e00c2042c12d0061020e7ee803081035a0c018407ba41e00c203cd461006101de316803080eb18ac01840738cae1952034c657059d019633c803080c719dc018405f8ce600c202ac67b006101060298054806705ec02f40318082513c57f8031002e01740194013a2c6028c00940578042015c00b8061827a145c003405786a6015a02fc25120e100fe104803e80671ce400381df0066017c3698acd276e2344875807923c6467c323806880bf1ce400340338066017a02ec0010292001a029c1df000d012e01180bf0652053201fc4c3009e00fa010c021289d01262fb860b0555) (q (ReplayFast.packedGroup 4 0x21c1828311041e01644a8804d038603ea005c60b001d000e0108007000a145c00a855702b21ba402980310002008c001808d0a163e4c354806f0232586c140400380120084029803b000e001428b8015005e1464042855700ee007c0ac803100020b8401180390bfe18240318003005a0094005810b04a604ac74080832a7e349c6bc8cc919d6328c6ae81651cd9002e0158021000e0024000898104d60c1c020400382b20b84001878b01060a02002c0090042014c01d8015005e001c0ac80010022016c0098005018200340ac86e905c2008c035803d1f26009c00594d903a1001602d86e902b21414260807d002201dc010803105c2008c00280870c0206c4006806b007a3e4c013813700160742009c0090042014c01d800700b61ba40ac8505098201f42818011002a00bc03b801f00020b841828311054608244ee8511061e004c4a8401580120084029803b000e0564018800105c2006c0b384c3098201f400a85030242077401e807f0846107c2ac8029003a11ac01f8018803b00c4010800702b2140c00082e102ce130c090803d0ab200a41fa8423004e0024029803b098201f414e806700e6015200cc0090042014c01d846b172201a403d401580120084029803b000e000400d8167098600640ac803105c213cc28b8519007a) (ReplayFast.packedGroup 1 0x5c004802100a600ec00082a300050006004802100a600ec00380050a2e00540178519010a155c00f80010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41587 : (runProg 6 (evenMask 217) (s41587,get4 s41587 0) p41587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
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
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h23 h30 h32 h46 h60 h64 h78 h79 h87 h91 h96 h104 h106 h111 h112 h124
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s41587 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,(R (R Z7596 u30 30) u64 64),(R u1 Z4 1)⟩,⟨Z887,(R Z4871 u78 78),Z887,Z887⟩,⟨Z1814,Z5749,Z1814,Z1814⟩,⟨(R u117 Z2744 117),(R Z6712 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3757,(R (R (R Z7758 u30 30) u64 64) u104 104),(R u68 Z174 68)⟩,⟨(R Z1097 u30 30),(R (R Z5196 u23 23) u87 87),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1986,(R Z6006 u104 104),Z1986,Z1986⟩,⟨(R u57 Z2916 57),Z6934,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4166,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1314 u30 30),(R (R Z5312 u23 23) u87 87),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2236 u111 111),Z6266,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7138,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4566 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5562,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2600,(R Z6490 u64 64),Z2600,Z2600⟩,⟨Z3359,(R (R Z7384 u46 46) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7656 u46 46),(R u65 Z25 65)⟩,⟨Z917,(R (R Z5061 u23 23) u87 87),Z917,Z917⟩,⟨(R u68 Z1853 68),(R Z5781 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),(R Z6763 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3809,(R Z7796 u64 64),(R u65 Z218 65)⟩,⟨Z1118,(R (R Z5230 u23 23) u87 87),Z1118,Z1118⟩,⟨Z2036,(R Z6086 u46 46),Z2036,Z2036⟩,⟨(R u121 Z2936 121),(R Z7012 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z450,(R (R (R Z4215 u23 23) u87 87) u106 106),Z450,Z450⟩,⟨Z1340,(R Z5373 u106 106),Z1340,Z1340⟩,⟨(R Z2316 u46 46),(R Z6326 u104 104),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3198,(R (R Z7171 u64 64) u111 111),Z3198,Z3198⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4751 u23 23) u78 78) u87 87),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u32 (R Z1627 u30 30) 32),Z5662,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2647,(R Z6550 u30 30),Z2647,Z2647⟩,⟨Z3420,(R Z7434 u30 30),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3689,(R Z7683 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),Z5111,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1909 117),Z5813,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2809 53),(R Z6829 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3859,(R Z7823 u46 46),(R Z276 u78 78)⟩,⟨(R Z1205 u23 23),(R (R Z5262 u23 23) u87 87),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u121 Z2123 121),(R Z6146 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2953 57),(R Z7049 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4246 u23 23) u87 87),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1390 91),Z5411,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6386 u46 46),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R Z3234 u64 64),(R Z7250 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4793 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1714,Z5694,Z1714,Z1714⟩,⟨(R u60 Z2683 60),(R Z6618 u111 111),(R u60 Z2683 60),(R u60 Z2683 60)⟩,⟨Z3472,(R Z7460 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3725,(R (R Z7722 u64 64) u104 104),(R u4 Z157 4)⟩,⟨(R u53 Z1033 53),(R Z5153 u106 106),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1959,Z5862,Z1959,Z1959⟩,⟨(R Z2881 u64 64),(R (R Z6873 u64 64) u104 104),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z3881,(R (R Z7851 u46 46) u64 64),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5283 u23 23) u87 87),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2194,Z6206,Z2194,Z2194⟩,⟨(R u121 Z3037 121),(R Z7097 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4384 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1469 u30 30),Z5537,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6446 u64 64),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3318,(R Z7297 u30 30),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z814 1),(R Z4850 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z5719,Z1765,Z1765⟩,⟨(R u53 Z2725 53),(R Z6666 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3528,(R Z7500 u64 64),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3594,(R Z7639 u46 46),(R u1 Z11 1)⟩,⟨Z895,(R Z4879 u78 78),Z895,Z895⟩,⟨Z1818,(R Z5757 u106 106),Z1818,Z1818⟩,⟨(R u117 Z2749 117),(R Z6727 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3778,(R (R (R Z7763 u30 30) u46 46) u111 111),(R u1 Z181 1)⟩,⟨(R Z1102 u30 30),(R (R Z5200 u23 23) u87 87),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2001,Z6022,Z2001,Z2001⟩,⟨(R u57 Z2921 57),(R Z6958 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4186,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1327,Z5332,Z1327,Z1327⟩,⟨(R Z2240 u111 111),(R Z6282 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7144 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z606,Z4605,Z606,Z606⟩,⟨(R (R Z1552 u78 78) u96 96),Z5575,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2607,Z6502,Z2607,Z2607⟩,⟨Z3376,(R (R Z7394 u46 46) u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,Z7665,(R u65 Z30 65)⟩,⟨(R u91 Z945 91),(R (R Z5065 u23 23) u87 87),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1864 68),(R Z5788 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2781 117),Z6780,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z242,Z3828,(R Z7806 u104 104),Z242⟩,⟨Z1123,(R (R Z5247 u23 23) u87 87),Z1123,Z1123⟩,⟨Z2053,(R Z6098 u64 64),Z2053,Z2053⟩,⟨(R u121 Z2940 121),(R (R Z7023 u46 46) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z461,(R (R Z4219 u23 23) u87 87),Z461,Z461⟩,⟨(R u91 Z1372 91),(R Z5381 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2321,(R Z6338 u111 111),Z2321,Z2321⟩,⟨Z3202,Z7191,Z3202,Z3202⟩⟩,⟨⟨Z663,(R (R (R Z4772 u23 23) u78 78) u87 87),Z663,Z663⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5667 u106 106),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2660,(R Z6562 u30 30),Z2660,Z2660⟩,⟨Z3427,Z7442,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3694,(R Z7687 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),Z5129,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),Z5826,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2833 117),(R (R Z6842 u30 30) u104 104),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z281,Z3863,(R (R Z7833 u46 46) u104 104),Z281⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z5267 u23 23) u87 87),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R Z2131 u106 106),(R Z6156 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2977 121),(R Z7067 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z522 91),(R (R Z4250 u23 23) u87 87),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1394,Z5521,Z1394,Z1394⟩,⟨Z2418,(R Z6400 u64 64),Z2418,Z2418⟩,⟨Z3246,(R (R Z7256 u30 30) u64 64),Z3246,Z3246⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R Z4816 u78 78) u106 106),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1729,Z5700,Z1729,Z1729⟩,⟨Z2698,(R Z6628 u64 64),Z2698,Z2698⟩,⟨Z3489,(R Z7467 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3732,(R (R Z7731 u64 64) u111 111),(R u68 Z162 68)⟩,⟨(R u117 Z1056 117),Z5163,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1971 u104 104),Z5871,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2890,(R (R Z6880 u46 46) u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u4 Z351 4),Z3885,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5288 u23 23) u87 87),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2207,(R Z6218 u46 46),Z2207,Z2207⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7117 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4497,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1476,(R Z5542 u106 106),Z1476,Z1476⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6455 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3325,(R Z7333 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z828 1),(R Z4855 u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1787,Z5724,Z1787,Z1787⟩,⟨(R u53 Z2729 53),(R Z6678 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3534,Z7510,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3611,(R Z7644 u30 30),(R u1 Z15 1)⟩,⟨Z903,(R Z4893 u78 78),Z903,Z903⟩,⟨(R u4 Z1828 4),(R Z5763 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2753,Z6740,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z193 1),Z3784,(R (R Z7768 u30 30) u64 64),(R u1 Z193 1)⟩,⟨Z1107,(R (R Z5206 u23 23) u87 87),Z1107,Z1107⟩,⟨(R (R Z2024 u104 104) u111 111),Z6034,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u57 Z2928 57),(R Z6978 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4198 u23 23) u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1331,Z5355,Z1331,Z1331⟩,⟨(R u60 Z2256 60),Z6294,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7151 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z619,Z4618,Z619,Z619⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5586,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2611,(R Z6518 u46 46),Z2611,Z2611⟩,⟨Z3385,(R Z7422 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R Z7672 u64 64),(R u65 Z34 65)⟩,⟨Z970,(R (R Z5071 u23 23) u87 87),Z970,Z970⟩,⟨(R u53 Z1879 53),Z5795,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2785 117),(R Z6789 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z250,Z3833,(R Z7811 u64 64),Z250⟩,⟨Z1127,(R (R Z5252 u23 23) u87 87),Z1127,Z1127⟩,⟨Z2083,Z6110,Z2083,Z2083⟩,⟨(R u121 Z2945 121),(R (R Z7031 u46 46) u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z469,(R (R Z4223 u23 23) u87 87),Z469,Z469⟩,⟨(R u91 Z1376 91),Z5386,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2344 u111 111),Z6350,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3206,(R Z7211 u46 46),Z3206,Z3206⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4776 u23 23) u78 78) u87 87),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5672,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,Z6570,Z2667,Z2667⟩,⟨Z3443,(R (R Z7447 u30 30) u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3710,(R (R Z7696 u30 30) u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),Z5139,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,Z5831,Z1937,Z1937⟩,⟨(R u117 Z2844 117),(R Z6846 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u79 Z309 79),Z3873,(R (R Z7838 u46 46) u104 104),(R u79 Z309 79)⟩,⟨(R Z1234 u96 96),(R (R (R Z5272 u23 23) u87 87) u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2151,(R Z6168 u64 64),Z2151,Z2151⟩,⟨Z2999,Z7077,Z2999,Z2999⟩⟩,⟨⟨(R u91 Z529 91),Z4294,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z5526,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R u112 Z2492 112),(R Z6412 u30 30),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R Z3261 u111 111),(R Z7271 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4838 u78 78),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1738,Z5707,Z1738,Z1738⟩,⟨(R Z2713 u124 124),(R Z6642 u111 111),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3496,(R Z7477 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3738,(R (R Z7744 u30 30) u46 46),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),Z5170,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1975,Z5974,Z1975,Z1975⟩,⟨Z2903,(R Z6897 u46 46),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z3982 u23 23) u78 78) u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),(R (R Z5299 u23 23) u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2215,(R Z6230 u64 64),Z2215,Z2215⟩,⟨(R u60 Z3072 60),(R Z7127 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u68 Z574 68),Z4520,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1496,(R Z5549 u106 106),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6470 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3337,(R Z7349 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4860 u78 78) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1796,Z5731,Z1796,Z1796⟩,⟨(R u53 Z2736 53),(R (R Z6690 u46 46) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3557,(R (R Z7556 u64 64) u104 104),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R (R Z7648 u30 30) u46 46),(R u65 Z21 65)⟩,⟨Z913,(R Z4899 u78 78),Z913,Z913⟩,⟨(R u4 Z1836 4),(R Z5775 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2757 53),Z6749,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3791,(R (R Z7786 u64 64) u104 104),(R u65 Z208 65)⟩,⟨Z1114,(R (R (R Z5225 u23 23) u87 87) u106 106),Z1114,Z1114⟩,⟨(R (R Z2028 u104 104) u111 111),Z6054,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u121 Z2932 121),(R (R Z6995 u30 30) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4210 u23 23) u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,Z5365,Z1336,Z1336⟩,⟨(R u112 Z2275 112),(R Z6310 u30 30),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7163 u46 46),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z639 79),Z4691,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1611 32),Z5657,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2635,(R Z6532 u64 64),Z2635,Z2635⟩,⟨Z3412,Z7429,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3675,(R Z7678 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),Z5087,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1900 117),Z5807,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2789 117),(R Z6819 u30 30),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z258,Z3840,(R (R Z7816 u64 64) u111 111),Z258⟩,⟨(R u32 Z1196 32),(R (R Z5257 u23 23) u87 87),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2095 57),(R Z6130 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u60 (R u57 Z2949 57) 60),Z7038,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4231 u23 23) u87 87),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1384 91),Z5395,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u112 Z2376 112),Z6370,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3211,(R Z7234 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z736 79),(R (R (R Z4782 u23 23) u78 78) u87 87),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u65 Z1700 65),Z5682,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u60 Z2675 60),(R Z6606 u104 104),(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3458,(R Z7451 u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3716,(R Z7708 u46 46),(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),(R Z5148 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1948 u46 46),Z5855,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2866,(R Z6860 u111 111),Z2866,Z2866⟩⟩,⟨⟨Z334,Z3877,(R Z7844 u46 46),Z334⟩,⟨(R u57 Z1245 57),(R (R Z5277 u23 23) u87 87),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2160,(R Z6194 u30 30),Z2160,Z2160⟩,⟨(R u57 Z3010 57),(R Z7085 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4376,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1447,(R Z5532 u106 106),Z1447,Z1447⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6432,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u112 Z3298 112),(R Z7288 u46 46),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z4845 u78 78),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1761,(R Z5713 u106 106),Z1761,Z1761⟩,⟨(R Z2718 u124 124),(R Z6656 u104 104),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3505,(R (R Z7485 u46 46) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3753,(R (R Z7751 u30 30) u111 111),(R u68 Z170 68)⟩,⟨Z1079,Z5183,Z1079,Z1079⟩,⟨Z1979,(R Z5990 u30 30),Z1979,Z1979⟩,⟨(R Z2909 u104 104),(R Z6913 u46 46),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4047 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1296,(R (R Z5305 u23 23) u87 87),Z1296,Z1296⟩,⟨Z2224,Z6246,Z2224,Z2224⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7133 u30 30) u46 46),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4550,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1531,Z5555,Z1531,Z1531⟩,⟨Z2582,(R Z6480 u46 46),Z2582,Z2582⟩,⟨Z3352,(R (R Z7358 u30 30) u46 46),Z3352,Z3352⟩⟩,⟨⟨Z871,(R (R Z4866 u78 78) u106 106),Z871,Z871⟩,⟨Z1803,Z5743,Z1803,Z1803⟩,⟨(R u117 Z2740 117),(R Z6702 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3564,(R Z7568 u30 30),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R Z7633 u30 30),(R u1 Z5 1)⟩,⟨Z888,(R Z4872 u78 78),Z888,Z888⟩,⟨Z1815,(R Z5753 u106 106),Z1815,Z1815⟩,⟨(R u117 Z2745 117),Z6716,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z175,Z3763,(R (R Z7759 u30 30) u46 46),Z175⟩,⟨(R Z1098 u30 30),(R (R Z5197 u23 23) u87 87),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1995,Z6010,Z1995,Z1995⟩,⟨(R u57 Z2917 57),(R Z6940 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4170,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,Z5329,Z1316,Z1316⟩,⟨(R Z2237 u111 111),(R Z6270 u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7140,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4586 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1548 u96 96),Z5564,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2601,(R Z6492 u64 64),Z2601,Z2601⟩,⟨Z3372,(R (R Z7387 u64 64) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,Z7658,(R u65 Z27 65)⟩,⟨(R (R Z938 u23 23) u27 27),(R (R Z5062 u23 23) u87 87),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u68 Z1854 68),(R Z5782 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),(R Z6769 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3823,Z7801,(R u65 Z219 65)⟩,⟨Z1119,(R (R Z5231 u23 23) u87 87),Z1119,Z1119⟩,⟨Z2040,(R Z6088 u46 46),Z2040,Z2040⟩,⟨(R u121 Z2937 121),(R Z7015 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z452,(R (R (R Z4216 u23 23) u87 87) u106 106),Z452,Z452⟩,⟨(R u91 Z1368 91),(R Z5374 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2318 u46 46),Z6330,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3199,(R Z7172 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z653,(R Z4767 u78 78),Z653,Z653⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5663 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2648,(R Z6552 u30 30),Z2648,Z2648⟩,⟨Z3422,(R Z7438 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3690,(R (R Z7684 u46 46) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),Z5114,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1911 117),Z5816,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2817 53),(R Z6835 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z277,Z3860,(R (R Z7827 u46 46) u111 111),Z277⟩,⟨Z1221,(R (R Z5263 u23 23) u87 87),Z1221,Z1221⟩,⟨(R u121 Z2125 121),Z6150,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2954 57),(R Z7052 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4247 u23 23) u87 87),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1391 91),Z5413,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2412,(R Z6390 u111 111),Z2412,Z2412⟩,⟨(R Z3235 u64 64),(R Z7252 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4794 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1718,Z5696,Z1718,Z1718⟩,⟨(R u60 Z2684 60),(R Z6620 u111 111),(R u60 Z2684 60),(R u60 Z2684 60)⟩,⟨Z3475,(R Z7462 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3726,(R Z7723 u46 46),(R u4 Z158 4)⟩,⟨(R u53 Z1041 53),(R Z5155 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1968,Z5864,Z1968,Z1968⟩,⟨Z2882,(R Z6874 u46 46),Z2882,Z2882⟩⟩,⟨⟨(R u4 Z345 4),Z3882,(R (R Z7852 u64 64) u111 111),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),(R (R Z5284 u23 23) u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2195,(R Z6210 u104 104),Z2195,Z2195⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7108 u30 30),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4400,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1470 u30 30),Z5538,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6450,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3319,(R Z7303 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z817 1),(R Z4851 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,Z5720,Z1771,Z1771⟩,⟨(R u53 Z2726 53),(R (R Z6670 u64 64) u104 104),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3530,Z7501,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,Z7641,(R u1 Z12 1)⟩,⟨Z897,(R Z4882 u78 78),Z897,Z897⟩,⟨(R u4 Z1822 4),(R Z5759 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2750 117),(R Z6730 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3780,(R (R Z7764 u30 30) u46 46),(R u1 Z182 1)⟩,⟨Z1103,(R (R Z5202 u23 23) u87 87),Z1103,Z1103⟩,⟨Z2003,(R Z6026 u64 64),Z2003,Z2003⟩,⟨(R u57 Z2922 57),(R Z6970 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4188,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,Z5339,Z1328,Z1328⟩,⟨(R Z2241 u111 111),(R Z6284 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7148 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z607,Z4607,Z607,Z607⟩,⟨Z1553,Z5576,Z1553,Z1553⟩,⟨Z2608,Z6506,Z2608,Z2608⟩,⟨Z3380,(R (R Z7396 u64 64) u111 111),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z7666 u64 64),(R u65 Z31 65)⟩,⟨(R u91 Z952 91),(R (R Z5067 u23 23) u87 87),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1865 u104 104),Z5790,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 Z2782 117),Z6781,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z243,Z3829,(R (R Z7807 u64 64) u104 104),Z243⟩,⟨Z1124,(R (R (R Z5248 u23 23) u87 87) u106 106),Z1124,Z1124⟩,⟨(R Z2054 u48 48),(R Z6100 u64 64),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2942 121),(R (R Z7026 u64 64) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z462,(R (R Z4220 u23 23) u87 87),Z462,Z462⟩,⟨(R u91 Z1373 91),Z5382,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2328,Z6342,Z2328,Z2328⟩,⟨Z3203,Z7197,Z3203,Z3203⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4773 u23 23) u78 78) u87 87),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1659,(R Z5668 u106 106),Z1659,Z1659⟩,⟨Z2661,(R (R Z6565 u30 30) u64 64),Z2661,Z2661⟩,⟨Z3428,(R Z7443 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3696,(R (R Z7691 u30 30) u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),Z5130,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1919,Z5827,Z1919,Z1919⟩,⟨(R u117 Z2834 117),(R Z6843 u30 30),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3864,(R Z7835 u104 104),(R (R Z302 u15 15) u23 23)⟩,⟨(R Z1231 u87 87),(R (R (R Z5268 u23 23) u87 87) u106 106),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2138,(R Z6158 u111 111),Z2138,Z2138⟩,⟨(R u121 Z2979 121),Z7068,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z523,(R (R Z4251 u23 23) u87 87),Z523,Z523⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z5522 u106 106),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6402,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨(R Z3258 u111 111),Z7263,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4817 u78 78),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1734,Z5701,Z1734,Z1734⟩,⟨Z2699,(R Z6630 u104 104),Z2699,Z2699⟩,⟨Z3491,(R Z7470 u46 46),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3733,(R (R Z7735 u30 30) u104 104),(R u68 Z163 68)⟩,⟨(R u117 Z1058 117),Z5164,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1972 u104 104),Z5954,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2894,(R (R Z6882 u64 64) u111 111),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z352 4),Z3886,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5290 u23 23) u87 87),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2210,(R Z6220 u46 46),Z2210,Z2210⟩,⟨(R u60 Z3060 60),(R Z7118 u30 30),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u4 Z563 4),Z4499,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1479,(R Z5543 u106 106),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6456 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3327,(R Z7339 u46 46),Z3327,Z3327⟩⟩,⟨⟨Z833,(R Z4857 u78 78),Z833,Z833⟩,⟨Z1788,Z5726,Z1788,Z1788⟩,⟨(R u53 Z2731 53),Z6682,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3550,(R Z7511 u64 64),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R Z7645 u30 30),(R u1 Z17 1)⟩,⟨Z905,(R Z4894 u78 78),Z905,Z905⟩,⟨(R u4 Z1831 4),(R Z5764 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2754 53),(R Z6744 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3786,Z7771,(R u65 Z202 65)⟩,⟨Z1108,(R (R Z5207 u23 23) u87 87),Z1108,Z1108⟩,⟨(R (R Z2025 u104 104) u111 111),Z6038,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u57 Z2929 57),(R Z6981 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4199 u23 23) u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1333,Z5362,Z1333,Z1333⟩,⟨(R u60 Z2258 60),Z6298,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7157 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z620 u15 15),Z4619,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u91 Z1592 91),(R Z5653 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2613,(R Z6522 u111 111),Z2613,Z2613⟩,⟨Z3386,Z7423,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3651,(R (R Z7674 u46 46) u104 104),Z35⟩,⟨(R u4 Z973 4),(R (R Z5072 u23 23) u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),Z5803,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2786 117),(R Z6792 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z251,Z3835,(R (R Z7812 u46 46) u111 111),Z251⟩,⟨Z1128,(R (R Z5253 u23 23) u87 87),Z1128,Z1128⟩,⟨(R u57 Z2086 57),Z6118,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2946,(R (R Z7033 u46 46) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4224 u23 23) u87 87),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1377 91),Z5389,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2345 u111 111),Z6354,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3207,(R Z7214 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u79 Z732 79),(R (R (R Z4778 u23 23) u78 78) u87 87),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u65 Z1692 65),Z5678,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u60 Z2668 60),(R Z6578 u104 104),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3452,(R Z7448 u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3712,(R Z7701 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),Z5140,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1945 u46 46),Z5833,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2846 117),(R (R Z6847 u30 30) u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u79 Z316 79),Z3874,(R (R (R Z7839 u46 46) u64 64) u104 104),(R u79 Z316 79)⟩,⟨Z1235,(R (R (R Z5273 u23 23) u87 87) u106 106),Z1235,Z1235⟩,⟨Z2152,Z6174,Z2152,Z2152⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z7078 u46 46),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4296,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1422 91),Z5528,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 Z2493 112),Z6418,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R Z3263 u111 111),(R (R Z7279 u46 46) u104 104),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z758,(R (R Z4839 u78 78) u106 106),Z758,Z758⟩,⟨Z1744,(R Z5708 u106 106),Z1744,Z1744⟩,⟨(R Z2714 u124 124),Z6646,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3498,(R (R Z7478 u64 64) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3739,(R Z7746 u30 30),(R u68 Z167 68)⟩,⟨(R Z1070 u87 87),Z5171,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z1976 u104 104),Z5978,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2906 u104 104),(R Z6900 u64 64),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z3983 u23 23) u78 78) u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,(R (R Z5301 u23 23) u87 87),Z1288,Z1288⟩,⟨Z2217,(R Z6232 u64 64),Z2217,Z2217⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7128 u30 30),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4546,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1497,(R Z5550 u106 106),Z1497,Z1497⟩,⟨Z2560,Z6474,Z2560,Z2560⟩,⟨Z3339,(R Z7352 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4862 u78 78) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,Z5738,Z1797,Z1797⟩,⟨(R u117 Z2737 117),(R Z6694 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3559,(R (R Z7563 u46 46) u64 64),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R (R Z7649 u30 30) u111 111),(R u65 Z22 65)⟩,⟨Z914,(R Z4900 u78 78),Z914,Z914⟩,⟨(R u4 Z1837 4),(R Z5777 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2758 53),(R Z6754 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3801,(R Z7790 u64 64),(R u65 Z212 65)⟩,⟨Z1115,(R (R Z5226 u23 23) u87 87),Z1115,Z1115⟩,⟨(R Z2029 u111 111),Z6070,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2933 121),(R (R Z6997 u30 30) u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z436,(R (R Z4212 u23 23) u87 87),Z436,Z436⟩,⟨Z1337,Z5367,Z1337,Z1337⟩,⟨(R (R Z2292 u106 106) u124 124),Z6314,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3195,(R (R Z7167 u46 46) u111 111),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z640 79),Z4705,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1612 32),Z5658,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2639,(R Z6538 u30 30),Z2639,Z2639⟩,⟨Z3413,(R Z7430 u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3677,Z7680,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),Z5103,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),Z5809,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2806,(R Z6823 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z264,Z3841,(R Z7817 u64 64),Z264⟩,⟨(R u32 Z1197 32),(R (R (R Z5258 u23 23) u87 87) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2100 57),(R Z6132 u30 30),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u60 (R u57 Z2950 57) 60),Z7042,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4232 u23 23) u87 87),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1387 91),Z5396,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 Z2377 112),Z6374,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3231,(R Z7237 u64 64),Z3231,Z3231⟩⟩,⟨⟨(R u79 Z737 79),(R (R (R Z4783 u23 23) u78 78) u87 87),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u65 Z1703 65),Z5683,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u60 Z2677 60),Z6610,(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3469,(R (R Z7452 u30 30) u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3719,(R Z7709 u111 111),(R u4 Z154 4)⟩,⟨Z1023,(R Z5149 u106 106),Z1023,Z1023⟩,⟨(R Z1949 u46 46),Z5856,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2869,(R Z6862 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u4 Z335 4),Z3878,(R (R Z7847 u64 64) u111 111),(R u4 Z335 4)⟩,⟨(R u57 Z1253 57),(R (R Z5279 u23 23) u87 87),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2161 u46 46),(R Z6196 u30 30),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3011 57),Z7087,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z546,Z4377,Z546,Z546⟩,⟨Z1459,Z5533,Z1459,Z1459⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z6434 u46 46),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨(R u112 Z3304 112),(R (R Z7289 u46 46) u64 64),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z4847 u78 78),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R Z1762 u106 106),(R Z5715 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2721 53),(R (R Z6658 u46 46) u104 104),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3517,(R (R Z7487 u64 64) u111 111),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3754,(R (R Z7753 u30 30) u64 64),(R u68 Z171 68)⟩,⟨Z1082,Z5186,Z1082,Z1082⟩,⟨Z1982,Z5994,Z1982,Z1982⟩,⟨(R Z2910 u104 104),(R Z6916 u64 64),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4048 u78 78),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1302,(R (R Z5306 u23 23) u87 87),Z1302,Z1302⟩,⟨Z2225,Z6250,Z2225,Z2225⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7134 u30 30) u111 111),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4551,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1533,Z5557,Z1533,Z1533⟩,⟨Z2584,(R Z6482 u111 111),Z2584,Z2584⟩,⟨Z3353,(R (R Z7359 u30 30) u111 111),Z3353,Z3353⟩⟩,⟨⟨Z879,(R (R Z4867 u78 78) u106 106),Z879,Z879⟩,⟨Z1805,Z5745,Z1805,Z1805⟩,⟨(R u117 Z2741 117),(R (R Z6706 u64 64) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3566,Z7576,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R Z7637 u104 104),(R u1 Z8 1)⟩,⟨Z890,(R Z4874 u78 78),Z890,Z890⟩,⟨Z1816,(R Z5755 u106 106),Z1816,Z1816⟩,⟨(R u117 Z2747 117),(R Z6721 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3775,(R (R Z7760 u30 30) u111 111),(R u1 Z176 1)⟩,⟨(R Z1100 u30 30),(R (R (R Z5198 u23 23) u87 87) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1998,(R Z6014 u46 46),Z1998,Z1998⟩,⟨(R u57 Z2918 57),(R Z6942 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4182,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1325,(R Z5330 u106 106),Z1325,Z1325⟩,⟨(R Z2238 u111 111),Z6274,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7141 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z599,Z4600,Z599,Z599⟩,⟨(R (R Z1549 u78 78) u96 96),Z5565,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2602,(R Z6494 u30 30),Z2602,Z2602⟩,⟨Z3373,(R Z7388 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R Z7659 u64 64),(R u65 Z28 65)⟩,⟨(R Z941 u27 27),(R (R (R Z5063 u23 23) u87 87) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1859 68),(R Z5784 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2763 53),(R Z6775 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z225,Z3826,(R Z7803 u104 104),Z225⟩,⟨Z1120,(R (R Z5233 u23 23) u87 87),Z1120,Z1120⟩,⟨(R Z2051 u48 48),(R Z6090 u111 111),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 Z2938 121),(R Z7018 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z453,(R (R Z4217 u23 23) u87 87),Z453,Z453⟩,⟨(R u91 Z1369 91),(R Z5376 u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2319 u46 46),(R Z6334 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3200,(R Z7178 u30 30),Z3200,Z3200⟩⟩,⟨⟨Z654,(R (R (R Z4768 u23 23) u78 78) u87 87),Z654,Z654⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5664 u106 106),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2649,(R (R Z6554 u30 30) u46 46),Z2649,Z2649⟩,⟨Z3424,Z7439,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3691,(R Z7685 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),Z5127,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),Z5823,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2818 53),(R Z6838 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3861,(R (R Z7829 u46 46) u64 64),(R Z279 u78 78)⟩,⟨Z1224,(R (R Z5264 u23 23) u87 87),Z1224,Z1224⟩,⟨(R u121 Z2126 121),(R Z6153 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2955 57),(R Z7058 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4248 u23 23) u87 87),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1392 91),Z5414,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2413,Z6394,Z2413,Z2413⟩,⟨Z3237,(R (R Z7253 u30 30) u46 46),Z3237,Z3237⟩⟩,⟨⟨(R u79 Z748 79),(R Z4795 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1720,Z5697,Z1720,Z1720⟩,⟨Z2693,Z6622,Z2693,Z2693⟩,⟨Z3483,(R Z7464 u46 46),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3727,(R Z7726 u64 64),(R u68 Z160 68)⟩,⟨(R u53 Z1043 53),(R Z5156 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1969,Z5865,Z1969,Z1969⟩,⟨(R Z2883 u64 64),(R (R Z6878 u46 46) u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),Z3883,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),(R (R Z5286 u23 23) u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,(R Z6212 u104 104),Z2196,Z2196⟩,⟨(R u121 Z3039 121),(R Z7114 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4408,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1471 u30 30),Z5540,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6453 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3321,(R Z7306 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z819 1),(R Z4853 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1776,Z5721,Z1776,Z1776⟩,⟨(R u53 Z2727 53),(R Z6673 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3531,(R Z7502 u30 30),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R Z7642 u64 64),(R u1 Z13 1)⟩,⟨Z899,(R Z4889 u78 78),Z899,Z899⟩,⟨(R u4 Z1825 4),(R Z5760 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2751 117),Z6734,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3782,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u1 Z186 1)⟩,⟨Z1104,(R (R Z5203 u23 23) u87 87),Z1104,Z1104⟩,⟨Z2016,(R Z6028 u64 64),Z2016,Z2016⟩,⟨(R u57 Z2926 57),(R Z6972 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4190 u23 23) u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1329,Z5352,Z1329,Z1329⟩,⟨Z2242,Z6286,Z2242,Z2242⟩,⟨Z3158,(R Z7149 u111 111),Z3158,Z3158⟩⟩,⟨⟨Z608,Z4614,Z608,Z608⟩,⟨(R u32 Z1557 32),Z5582,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2609,(R Z6510 u104 104),Z2609,Z2609⟩,⟨Z3382,(R Z7397 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R Z7670 u111 111),(R u65 Z32 65)⟩,⟨(R u91 Z958 91),(R (R Z5068 u23 23) u87 87),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1871,Z5792,Z1871,Z1871⟩,⟨(R u117 Z2783 117),(R Z6783 u30 30),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z248,Z3830,(R Z7808 u46 46),Z248⟩,⟨Z1125,(R (R Z5249 u23 23) u87 87),Z1125,Z1125⟩,⟨(R Z2055 u48 48),Z6102,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2943 121),(R Z7027 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z464,(R (R Z4221 u23 23) u87 87),Z464,Z464⟩,⟨(R u91 Z1374 91),Z5384,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2330,(R Z6346 u64 64),Z2330,Z2330⟩,⟨Z3204,(R Z7198 u46 46),Z3204,Z3204⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R (R Z4774 u23 23) u78 78) u87 87) u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z5670 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R (R Z6566 u30 30) u64 64),Z2665,Z2665⟩,⟨Z3430,(R Z7444 u30 30),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3707,(R (R Z7693 u30 30) u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),Z5137,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,Z5828,Z1924,Z1924⟩,⟨(R u117 Z2835 117),(R (R Z6844 u30 30) u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3866,(R (R Z7836 u64 64) u104 104),(R Z303 u15 15)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R (R Z5269 u23 23) u87 87) u106 106),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2140,Z6162,Z2140,Z2140⟩,⟨(R u121 Z2981 121),Z7071,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R (R Z4252 u23 23) u87 87),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u60 Z1409 60),Z5523,(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨(R (R Z2424 u15 15) u48 48),Z6406,(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,⟨Z3259,(R Z7264 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z4818 u78 78),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1735,Z5703,Z1735,Z1735⟩,⟨Z2704,Z6634,Z2704,Z2704⟩,⟨Z3493,(R Z7473 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3735,(R (R Z7740 u30 30) u64 64),(R u68 Z164 68)⟩,⟨(R u117 Z1059 117),Z5167,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1973 u104 104),Z5958,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2896,(R Z6883 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z3907 u23 23) u87 87),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5291 u23 23) u87 87),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2212,(R Z6222 u111 111),Z2212,Z2212⟩,⟨(R u60 Z3061 60),Z7119,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u4 Z564 4),Z4506,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1481,(R Z5545 u106 106),Z1481,Z1481⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6458,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3331,(R Z7342 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z840 65),(R Z4858 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1789,Z5728,Z1789,Z1789⟩,⟨(R u53 Z2732 53),Z6684,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3553,Z7520,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R (R Z7646 u30 30) u104 104),(R u1 Z18 1)⟩,⟨Z908,(R Z4896 u78 78),Z908,Z908⟩,⟨(R u4 Z1833 4),(R Z5767 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2755 53),Z6746,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3787,(R Z7773 u111 111),(R u65 Z206 65)⟩,⟨Z1110,(R (R Z5223 u23 23) u87 87),Z1110,Z1110⟩,⟨(R Z2026 u104 104),Z6042,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2930 121),(R Z6988 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4206 u23 23) u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1334,(R Z5363 u106 106),Z1334,Z1334⟩,⟨(R Z2264 u48 48),Z6302,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7159 u46 46) u104 104),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z637 79),Z4635,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u79 Z1595 79),Z5654,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2623,Z6526,Z2623,Z2623⟩,⟨Z3390,(R Z7424 u30 30),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3671,(R Z7676 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),Z5077,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),Z5805,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2787 117),Z6794,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z254,Z3837,(R Z7813 u46 46),Z254⟩,⟨Z1182,(R (R Z5254 u23 23) u87 87),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6122,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R (R Z7035 u64 64) u111 111),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4229 u23 23) u87 87),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1378 91),Z5391,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2346,Z6358,Z2346,Z2346⟩,⟨Z3208,(R Z7226 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z733 79),(R (R (R Z4779 u23 23) u78 78) u87 87),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1694 65),Z5679,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2670,(R Z6590 u111 111),Z2670,Z2670⟩,⟨Z3454,(R (R Z7449 u30 30) u46 46),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3713,Z7703,(R u4 Z150 4)⟩,⟨(R u68 Z1013 68),Z5144,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1946 u46 46),Z5834,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2857 u87 87),(R Z6852 u46 46),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u79 Z322 79),Z3875,(R (R (R Z7841 u64 64) u104 104) u111 111),(R u79 Z322 79)⟩,⟨(R u57 Z1242 57),(R (R (R Z5275 u23 23) u87 87) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2157 u46 46),Z6178,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z7081 u64 64),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u79 Z532 79),Z4310,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u91 Z1423 91),Z5530,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 Z2496 112),Z6422,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3292,(R (R Z7282 u64 64) u104 104),Z3292,Z3292⟩⟩,⟨⟨(R u32 Z770 32),(R Z4840 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1750,(R Z5709 u106 106),Z1750,Z1750⟩,⟨(R Z2716 u124 124),(R Z6650 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3501,(R (R Z7483 u46 46) u111 111),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3741,(R (R Z7747 u30 30) u64 64),(R u68 Z168 68)⟩,⟨Z1076,Z5179,Z1076,Z1076⟩,⟨Z1977,Z5982,Z1977,Z1977⟩,⟨Z2907,Z6904,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z3984 u23 23) u78 78) u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1290,(R (R Z5302 u23 23) u87 87),Z1290,Z1290⟩,⟨Z2219,Z6234,Z2219,Z2219⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7131 u30 30) u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4548,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1498,Z5551,Z1498,Z1498⟩,⟨Z2576,Z6476,Z2576,Z2576⟩,⟨Z3341,(R (R Z7356 u30 30) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z859,(R (R Z4863 u78 78) u106 106),Z859,Z859⟩,⟨Z1799,Z5739,Z1799,Z1799⟩,⟨(R u117 Z2738 117),(R (R Z6698 u46 46) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3560,(R Z7566 u64 64),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R Z7650 u30 30),(R u65 Z23 65)⟩,⟨Z915,(R (R Z5057 u23 23) u87 87),Z915,Z915⟩,⟨(R u4 Z1838 4),(R Z5778 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2759 53),Z6756,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3803,(R Z7792 u46 46),(R u65 Z213 65)⟩,⟨Z1116,(R (R Z5227 u23 23) u87 87),Z1116,Z1116⟩,⟨Z2033,(R Z6078 u104 104),Z2033,Z2033⟩,⟨(R u121 Z2934 121),(R (R Z7000 u30 30) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z440,(R (R (R Z4213 u23 23) u87 87) u106 106),Z440,Z440⟩,⟨Z1338,Z5369,Z1338,Z1338⟩,⟨Z2295,Z6318,Z2295,Z2295⟩,⟨Z3196,(R Z7168 u46 46),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z641 79),Z4707,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 Z1614 32),Z5659,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2645,(R (R Z6546 u30 30) u104 104),Z2645,Z2645⟩,⟨Z3415,Z7432,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3684,(R Z7681 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),(R Z5105 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1905 117),Z5810,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2807 53),(R Z6825 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z270,Z3854,(R (R Z7819 u46 46) u104 104),Z270⟩,⟨(R u32 Z1200 32),(R (R Z5259 u23 23) u87 87),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2102 57),Z6138,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2951 57),(R Z7043 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z493,(R (R Z4234 u23 23) u87 87),Z493,Z493⟩,⟨(R u91 Z1388 91),Z5407,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2382,Z6382,Z2382,Z2382⟩,⟨(R Z3232 u64 64),(R Z7244 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4788 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1706,Z5686,Z1706,Z1706⟩,⟨(R u60 Z2680 60),Z6612,(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3470,(R Z7455 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3721,(R Z7711 u64 64),(R u4 Z155 4)⟩,⟨(R u53 Z1030 53),(R Z5151 u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1950 u46 46),Z5858,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2878,(R Z6868 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z339 4),Z3879,(R (R Z7849 u46 46) u111 111),(R u4 Z339 4)⟩,⟨(R u57 Z1254 57),(R (R Z5280 u23 23) u87 87),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2162 u46 46),Z6202,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3013 57),(R Z7091 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4379,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1461,Z5534,Z1461,Z1461⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6436 u46 46),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R (R Z3312 u96 96) u124 124),(R (R Z7291 u64 64) u111 111),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4848 u78 78),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1763 u106 106),(R Z5716 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2722 53),(R (R Z6662 u104 104) u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3521,(R Z7488 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3755,(R (R Z7754 u30 30) u104 104),(R u68 Z172 68)⟩,⟨Z1088,Z5189,Z1088,Z1088⟩,⟨Z1984,Z5998,Z1984,Z1984⟩,⟨(R Z2911 u104 104),(R Z6922 u30 30),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z387,(R (R Z4122 u23 23) u87 87),Z387,Z387⟩,⟨(R Z1310 u30 30),(R (R Z5308 u23 23) u87 87),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2230,(R Z6254 u30 30),Z2230,Z2230⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7135 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4553 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1535,Z5558,Z1535,Z1535⟩,⟨Z2585,Z6486,Z2585,Z2585⟩,⟨Z3355,(R (R Z7361 u30 30) u64 64),Z3355,Z3355⟩⟩,⟨⟨Z882,(R Z4868 u78 78),Z882,Z882⟩,⟨Z1808,Z5746,Z1808,Z1808⟩,⟨(R u117 Z2742 117),(R Z6709 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3568,(R Z7584 u46 46),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3593,Z7638,(R u1 Z9 1)⟩,⟨Z894,(R Z4875 u78 78),Z894,Z894⟩,⟨Z1817,(R Z5756 u106 106),Z1817,Z1817⟩,⟨(R u117 Z2748 117),(R Z6725 u104 104),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3776,(R (R Z7762 u30 30) u64 64),(R u1 Z180 1)⟩,⟨(R Z1101 u30 30),(R (R Z5199 u23 23) u87 87),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2000,(R Z6018 u111 111),Z2000,Z2000⟩,⟨(R u57 Z2920 57),(R Z6945 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z410,Z4184,Z410,Z410⟩,⟨Z1326,Z5331,Z1326,Z1326⟩,⟨Z2239,(R Z6278 u46 46),Z2239,Z2239⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7142 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z605,Z4604,Z605,Z605⟩,⟨(R (R Z1550 u78 78) u96 96),Z5573,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2606,Z6498,Z2606,Z2606⟩,⟨Z3375,(R (R Z7392 u46 46) u111 111),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R Z7663 u46 46),(R u65 Z29 65)⟩,⟨(R (R Z942 u23 23) u27 27),(R (R Z5064 u23 23) u87 87),(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R u68 Z1860 68),(R Z5785 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2780 117),(R Z6778 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z228,Z3827,(R (R Z7804 u46 46) u104 104),Z228⟩,⟨Z1122,(R (R Z5234 u23 23) u87 87),Z1122,Z1122⟩,⟨(R Z2052 u48 48),Z6094,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2939 121),(R Z7021 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z459,(R (R Z4218 u23 23) u87 87),Z459,Z459⟩,⟨(R u91 Z1370 91),(R Z5378 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2320 u46 46),(R Z6336 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3201,(R Z7184 u46 46),Z3201,Z3201⟩⟩,⟨⟨Z657,(R (R (R Z4770 u23 23) u78 78) u87 87),Z657,Z657⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5666 u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2658,(R (R Z6556 u30 30) u46 46),Z2658,Z2658⟩,⟨Z3425,(R Z7440 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3692,(R (R Z7686 u64 64) u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R Z5128 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),Z5824,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2820 53),(R Z6839 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3862,(R (R Z7831 u64 64) u111 111),(R Z280 u78 78)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5266 u23 23) u87 87),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u121 Z2128 121),(R Z6154 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2956 57),(R Z7064 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4249 u23 23) u87 87),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u91 Z1393 91),Z5417,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2415,(R Z6398 u64 64),Z2415,Z2415⟩,⟨Z3244,(R (R Z7254 u30 30) u111 111),Z3244,Z3244⟩⟩,⟨⟨(R u79 Z752 79),(R Z4798 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1726,Z5698,Z1726,Z1726⟩,⟨Z2696,(R Z6626 u64 64),Z2696,Z2696⟩,⟨Z3488,Z7466,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3729,(R (R Z7729 u46 46) u64 64),(R u68 Z161 68)⟩,⟨(R Z1044 u23 23),Z5157,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1970,Z5868,Z1970,Z1970⟩,⟨(R Z2885 u64 64),(R Z6879 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z3884,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),(R (R Z5287 u23 23) u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,Z6214,Z2198,Z2198⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7116,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4491,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1472 u30 30),Z5541,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6454 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3323,(R Z7322 u30 30),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z825 1),(R Z4854 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1782,Z5723,Z1782,Z1782⟩,⟨(R u53 Z2728 53),(R Z6674 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3533,(R Z7508 u46 46),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3609,(R Z7643 u30 30),(R u1 Z14 1)⟩,⟨Z901,(R Z4890 u78 78),Z901,Z901⟩,⟨(R u4 Z1827 4),(R Z5762 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2752 117),(R Z6738 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3783,(R (R (R Z7767 u30 30) u64 64) u111 111),(R u1 Z192 1)⟩,⟨Z1105,(R (R Z5204 u23 23) u87 87),Z1105,Z1105⟩,⟨Z2022,Z6030,Z2022,Z2022⟩,⟨(R u57 Z2927 57),(R Z6976 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4192 u23 23) u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1330,Z5354,Z1330,Z1330⟩,⟨(R u60 Z2245 60),(R Z6290 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7150,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z609,Z4617,Z609,Z609⟩,⟨(R (R (R Z1579 u15 15) u23 23) u27 27),Z5583,(R (R (R Z1579 u15 15) u23 23) u27 27),(R (R (R Z1579 u15 15) u23 23) u27 27)⟩,⟨Z2610,Z6514,Z2610,Z2610⟩,⟨Z3384,(R Z7419 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,Z7671,(R u65 Z33 65)⟩,⟨(R Z966 u87 87),(R (R Z5069 u23 23) u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u53 Z1874 53),Z5794,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2784 117),(R Z6787 u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z249,Z3831,Z7810,Z249⟩,⟨Z1126,(R (R Z5250 u23 23) u87 87),Z1126,Z1126⟩,⟨(R Z2056 u48 48),Z6106,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2944 121),(R Z7030 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z466,(R (R Z4222 u23 23) u87 87),Z466,Z466⟩,⟨(R u91 Z1375 91),Z5385,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2342 u111 111),(R Z6348 u64 64),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3205,(R Z7201 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4775 u23 23) u78 78) u87 87),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R Z5671 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2666,(R (R Z6568 u30 30) u64 64),Z2666,Z2666⟩,⟨Z3441,(R Z7445 u30 30),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3708,(R Z7695 u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5138 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1928,Z5830,Z1928,Z1928⟩,⟨(R u117 Z2843 117),(R (R Z6845 u30 30) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3868,(R (R (R Z7837 u46 46) u104 104) u111 111),(R (R Z306 u15 15) u23 23)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R (R Z5271 u23 23) u87 87) u106 106),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2145,(R Z6166 u64 64),Z2145,Z2145⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7072 u30 30),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4275 u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z5524,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z6410 u30 30),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨(R Z3260 u111 111),(R Z7268 u46 46),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4825 u78 78),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1736,Z5704,Z1736,Z1736⟩,⟨Z2705,(R Z6638 u46 46),Z2705,Z2705⟩,⟨Z3495,(R (R Z7475 u46 46) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3737,(R Z7743 u30 30),(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),Z5168,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1974 u104 104),Z5970,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2900,(R Z6891 u30 30),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z3981 u23 23) u78 78) u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),(R (R Z5298 u23 23) u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2213,Z6226,Z2213,Z2213⟩,⟨(R u60 Z3062 60),(R Z7124 u46 46),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u4 Z566 4),Z4508,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1495,(R Z5547 u106 106),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6462,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3333,(R Z7343 u30 30),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4859 u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1790,Z5730,Z1790,Z1790⟩,⟨(R u53 Z2735 53),(R Z6686 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3555,(R (R Z7530 u30 30) u64 64),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R Z7647 u30 30),(R u65 Z20 65)⟩,⟨Z911,(R Z4897 u78 78),Z911,Z911⟩,⟨(R u4 Z1834 4),(R Z5774 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2756 53),(R Z6747 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3789,(R Z7775 u64 64),(R u65 Z207 65)⟩,⟨Z1113,(R (R Z5224 u23 23) u87 87),Z1113,Z1113⟩,⟨(R (R Z2027 u104 104) u111 111),Z6050,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u121 Z2931 121),(R Z6991 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4208 u23 23) u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1335,Z5364,Z1335,Z1335⟩,⟨(R u112 Z2273 112),Z6306,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7162 u64 64) u104 104),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z638 79),Z4679,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5655,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2634,(R Z6530 u64 64),Z2634,Z2634⟩,⟨Z3405,(R Z7428 u104 104),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3674,(R (R Z7677 u64 64) u104 104),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),Z5080,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1891 53),Z5806,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2788 117),Z6798,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z257,Z3839,(R (R Z7814 u46 46) u64 64),Z257⟩,⟨(R u32 Z1193 32),(R (R Z5256 u23 23) u87 87),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2093 57),Z6126,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7036 u64 64),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4230 u23 23) u87 87),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1381 91),Z5393,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2347 u111 111),(R Z6362 u30 30),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3209,(R Z7228 u30 30),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z734 79),(R (R (R Z4780 u23 23) u78 78) u87 87),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u65 Z1698 65),Z5681,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u60 Z2671 60),Z6602,(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3456,(R (R Z7450 u30 30) u111 111),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3715,(R Z7704 u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),Z5147,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1947,Z5837,Z1947,Z1947⟩,⟨Z2859,(R Z6855 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R Z330 u87 87),Z3876,(R (R Z7843 u46 46) u111 111),(R Z330 u87 87)⟩,⟨(R u57 Z1244 57),(R (R (R Z5276 u23 23) u87 87) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2159 u46 46),Z6182,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7083,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u91 Z535 91),Z4312,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5531,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 Z2499 112),Z6430,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u112 Z3293 112),(R (R Z7287 u46 46) u111 111),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u32 Z772 32),(R Z4841 u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1760 u106 106),(R Z5711 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2717 u124 124),(R Z6654 u104 104),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3503,(R Z7484 u46 46),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3750,(R Z7749 u30 30),(R u68 Z169 68)⟩,⟨Z1077,Z5182,Z1077,Z1077⟩,⟨Z1978,Z5986,Z1978,Z1978⟩,⟨(R Z2908 u104 104),(R Z6907 u30 30),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4046 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1291,(R (R Z5303 u23 23) u87 87),Z1291,Z1291⟩,⟨Z2223,Z6238,Z2223,Z2223⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7132 u30 30),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4549,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1499,Z5553,Z1499,Z1499⟩,⟨Z2581,(R Z6478 u46 46),Z2581,Z2581⟩,⟨Z3351,(R Z7357 u30 30),Z3351,Z3351⟩⟩,⟨⟨Z864,(R (R Z4864 u78 78) u106 106),Z864,Z864⟩,⟨Z1802,Z5742,Z1802,Z1802⟩,⟨(R u117 Z2739 117),(R (R Z6700 u46 46) u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3563,Z7567,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R (R Z7651 u30 30) u64 64),(R u65 Z24 65)⟩,⟨Z916,(R (R Z5059 u23 23) u87 87),Z916,Z916⟩,⟨(R u68 Z1848 68),(R Z5779 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2760 53),(R Z6760 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3806,(R (R Z7795 u64 64) u111 111),(R u65 Z214 65)⟩,⟨Z1117,(R (R Z5229 u23 23) u87 87),Z1117,Z1117⟩,⟨Z2034,Z6082,Z2034,Z2034⟩,⟨(R u121 Z2935 121),(R Z7008 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z447,(R (R (R Z4214 u23 23) u87 87) u106 106),Z447,Z447⟩,⟨Z1339,Z5372,Z1339,Z1339⟩,⟨Z2310,Z6322,Z2310,Z2310⟩,⟨Z3197,(R (R Z7169 u46 46) u64 64),Z3197,Z3197⟩⟩,⟨⟨Z645,Z4720,Z645,Z645⟩,⟨(R u32 Z1623 32),Z5661,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2646,(R (R Z6548 u30 30) u104 104),Z2646,Z2646⟩,⟨Z3417,(R Z7433 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3686,(R (R Z7682 u46 46) u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),Z5107,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),Z5812,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2808 53),(R Z6828 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3858,(R (R Z7822 u64 64) u104 104),(R Z275 u78 78)⟩,⟨(R u32 Z1202 32),(R (R Z5260 u23 23) u87 87),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2121 121),Z6142,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2952 57),Z7048,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z497,(R (R Z4238 u23 23) u87 87),Z497,Z497⟩,⟨(R u91 Z1389 91),Z5410,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u112 Z2388 112),Z6384,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3233 u64 64),(R Z7247 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4789 u78 78) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,Z5693,Z1712,Z1712⟩,⟨(R u60 Z2681 60),(R Z6614 u46 46),(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3471,(R Z7457 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3722,(R (R Z7719 u46 46) u104 104),(R u4 Z156 4)⟩,⟨(R u53 Z1032 53),(R Z5152 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1957,Z5859,Z1957,Z1957⟩,⟨(R Z2880 u64 64),(R (R Z6870 u46 46) u104 104),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z3880,(R (R (R Z7850 u46 46) u64 64) u111 111),(R u4 Z340 4)⟩,⟨(R Z1256 u27 27),(R (R Z5281 u23 23) u87 87),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2189,Z6204,Z2189,Z2189⟩,⟨(R u121 Z3036 121),(R Z7094 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4380,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1464,Z5536,Z1464,Z1464⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6442,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3317,(R Z7292 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z811,(R (R Z4849 u78 78) u106 106),Z811,Z811⟩,⟨(R Z1764 u106 106),Z5717,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2724 53),(R (R Z6664 u104 104) u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3527,Z7499,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3756,(R (R (R Z7755 u30 30) u46 46) u104 104),(R u68 Z173 68)⟩,⟨Z1095,(R (R Z5194 u23 23) u87 87),Z1095,Z1095⟩,⟨Z1985,Z6002,Z1985,Z1985⟩,⟨(R u57 Z2914 57),(R Z6928 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4124 u23 23) u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1311 u30 30),(R (R Z5309 u23 23) u87 87),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2235,Z6262,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7136 u30 30) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4555 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1544,Z5560,Z1544,Z1544⟩,⟨Z2599,(R Z6489 u64 64),Z2599,Z2599⟩,⟨Z3357,(R Z7369 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z885,(R Z4870 u78 78),Z885,Z885⟩,⟨Z1813,Z5748,Z1813,Z1813⟩,⟨(R u117 Z2743 117),(R Z6710 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3569,Z7586,Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41587 ok41587)
