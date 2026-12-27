import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s10709 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 6107603027) (lf 5637390364) (lf 12349341752)) (node (lf 117657878806662) (lf 811051) (lf 8322285596) (lf 117657878806662)) (node (lf 8707655931444491223180) (lf 140754603065534) (lf 126452159528990) (lf 8707655931444491223180)) (node (lf 4228309023) (lf 3424627) (lf 963872580879171642) (lf 4228309023))) (node (node (lf 122887) (lf 12691760790363645214744) (lf 1144008871808172060) (lf 15570567272)) (node (lf 102264984453258) (lf 8389501005) (lf 3624304670) (lf 102264984453258)) (node (lf 7583703057) (lf 3277079) (lf 7896044227642150830124) (lf 7583703057)) (node (lf 127008023109831) (lf 3473791) (lf 8322236500) (lf 127008023109831))) (node (node (lf 1646737) (lf 69825498701855) (lf 6040240156) (lf 1646737)) (node (lf 10551960982613777399830) (lf 13577312605488510795824) (lf 139646432886814) (lf 10551960982613777399830)) (node (lf 3825639449) (lf 3440955) (lf 94565517000748) (lf 3825639449)) (node (lf 1679437) (lf 3624124421) (lf 720658413281001486) (lf 1679437))) (node (node (lf 9731956877) (lf 827491) (lf 963882476215304220) (lf 9731956877)) (node (lf 7046897705) (lf 1007675) (lf 113257214492702) (lf 7046897705)) (node (lf 68723570860061) (lf 3391835) (lf 963882476215304246) (lf 68723570860061)) (node (lf 8781650092566125265038) (lf 112159246516300) (lf 855771900197453846) (lf 8781650092566125265038)))) (node (node (node (lf 1204359) (lf 1531272257522516036) (lf 7516438556) (lf 140750106132540)) (node (lf 5972893717) (lf 1941675) (lf 8322416668) (lf 5972893717)) (node (lf 12819243151) (lf 3416479) (lf 94564040212524) (lf 12819243151)) (node (lf 11732696719070832541726) (lf 3187075) (lf 1035930175722438714) (lf 11732696719070832541726))) (node (node (lf 1171591) (lf 12765696389844703002650) (lf 113254932578332) (lf 122059079008326)) (node (lf 102264984453258) (lf 8523751535) (lf 6040223774) (lf 102264984453258)) (node (lf 3959873587) (lf 3522847) (lf 837764097012875308) (lf 3959873587)) (node (lf 5973352521) (lf 8925724700) (lf 117656066588758) (lf 5973352521))) (node (node (lf 9597722763) (lf 52232909873183) (lf 918836583665713180) (lf 9597722763)) (node (lf 10805772432) (lf 8523800679) (lf 102260621656094) (lf 10805772432)) (node (lf 94905178124558541550665754) (lf 3375425) (lf 6040240180) (lf 94905178124558541550665754)) (node (lf 936861435992506508) (lf 113258757996574) (lf 936836692953399310) (lf 936861435992506508))) (node (node (lf 1543675923) (lf 130857454854342) (lf 113257214492700) (lf 1543675923)) (node (lf 1417387) (lf 1711436586065690684) (lf 7516880926) (lf 1417387)) (node (lf 4094009373) (lf 3408225) (lf 7516930102) (lf 4094009373)) (node (lf 62127843434573) (lf 9060483156) (lf 114359276273686) (lf 62127843434573)))) (node (node (node (lf 1335443) (lf 103367511432038939215151126) (lf 94561624227868) (lf 13288865862)) (node (lf 14563877013) (lf 130857723052202) (lf 94563637493790) (lf 14563877013)) (node (lf 16040386703) (lf 3178761) (lf 94564040228908) (lf 16040386703)) (node (lf 1441185969646010416) (lf 3416479) (lf 102262098362426) (lf 1441185969646010416))) (node (node (lf 79791760605869320014184452) (lf 1826911) (lf 6442876956) (lf 17181573200)) (node (lf 33537050976269) (lf 16040911055) (lf 102258474139678) (lf 33537050976269)) (node (lf 34638441930791) (lf 3309863) (lf 963864884968865836) (lf 34638441930791)) (node (lf 1663051) (lf 8926167068) (lf 8322416736) (lf 1663051))) (node (node (lf 81000833945388945089052676) (lf 140202699579599) (lf 102260621656092) (lf 81000833945388945089052676)) (node (lf 55528894341157) (lf 7986667575) (lf 102262098051102) (lf 55528894341157)) (node (lf 104466222637226) (lf 3342663) (lf 102262903357492) (lf 104466222637226)) (node (lf 52232104501263) (lf 9060614174) (lf 122055320911886) (lf 52232104501263))) (node (node (lf 10403111059) (lf 62129454243913) (lf 117655261069340) (lf 10403111059)) (node (lf 1417261) (lf 14093884496544902529118) (lf 117656066375710) (lf 1417261)) (node (lf 68723570810909) (lf 3457383) (lf 7600977394952135344186) (lf 68723570810909)) (node (lf 53331750395921) (lf 9060614240) (lf 10738679834) (lf 53331750395921)))) (node (node (node (lf 303109) (lf 1777753) (lf 963864884028997660) (lf 140751448309840)) (node (lf 50029859676187) (lf 7584194605) (lf 1035922479140667422) (lf 50029859676187)) (node (lf 1071961176731336846) (lf 3326217) (lf 94566321930284) (lf 1071961176731336846)) (node (lf 1613893) (lf 3539325) (lf 963882476483821644) (lf 1613893))) (node (node (lf 1646727) (lf 53332690034719) (lf 139646432870428) (lf 1646727)) (node (lf 34636696870927) (lf 62129856716849) (lf 6040240158) (lf 34636696870927)) (node (lf 93696104703966975552176150) (lf 3408183) (lf 94564711661612) (lf 93696104703966975552176150)) (node (lf 6107521035) (lf 9060614172) (lf 720657313635139596) (lf 6107521035))) (node (node (lf 927820697673220230) (lf 53332690018385) (lf 102262098051100) (lf 927820697673220230)) (node (lf 10847144904496058220550) (lf 17248887001) (lf 112156226453534) (lf 10847144904496058220550)) (node (lf 4094124077) (lf 3424599) (lf 7516979252) (lf 4094124077)) (node (lf 131405666967695) (lf 837764092583575557) (lf 10738630676) (lf 131405666967695))) (node (node (lf 10201768068) (lf 893003) (lf 8322236444) (lf 10201768068)) (node (lf 103915728511141) (lf 115457101795695841518534718) (lf 7516979230) (lf 103915728511141)) (node (lf 1564735) (lf 3457393) (lf 927843783860142138) (lf 1564735)) (node (lf 114912791199888) (lf 3624124444) (lf 11007164452) (lf 114912791199888))))) (node (node (node (node (lf 1138821) (lf 6107619411) (lf 117653515780124) (lf 855787294031331388)) (node (lf 1677910037) (lf 614443) (lf 139646433230876) (lf 1677910037)) (node (lf 8707709976289488437388) (lf 140203706269886) (lf 8322416670) (lf 8707709976289488437388)) (node (lf 8523341879) (lf 3539315) (lf 963872582355566650) (lf 8523341879))) (node (node (lf 188423) (lf 12691792317210438467608) (lf 3624304668) (lf 2097312)) (node (lf 10403070090) (lf 8389500973) (lf 102258474123294) (lf 10403070090)) (node (lf 97318323159184) (lf 3293463) (lf 837764095133827116) (lf 97318323159184)) (node (lf 4899528773) (lf 3506559) (lf 7516979284) (lf 4899528773))) (node (node (lf 7379454317793767374980) (lf 52232909938767) (lf 6442893340) (lf 7379454317793767374980)) (node (lf 10805772432) (lf 974931) (lf 918836583665713182) (lf 10805772432)) (node (lf 12416516248) (lf 3506491) (lf 94566322307116) (lf 12416516248)) (node (lf 12249124497688531386380) (lf 3624124423) (lf 720660612304289806) (lf 12249124497688531386380))) (node (node (lf 10805715087) (lf 843875) (lf 112156226453532) (lf 10805715087)) (node (lf 12416524455) (lf 208915598884972) (lf 113258019799070) (lf 12416524455)) (node (lf 4094074925) (lf 3490139) (lf 6040485942) (lf 4094074925)) (node (lf 8781650092016033906830) (lf 963883579015348302) (lf 10738647062) (lf 8781650092016033906830)))) (node (node (node (lf 1335431) (lf 1761367) (lf 8321744924) (lf 12751994942)) (node (lf 5973155865) (lf 1958091) (lf 94561624227870) (lf 5973155865)) (node (lf 16040468623) (lf 3514795) (lf 927836086473244716) (lf 16040468623)) (node (lf 17114325179) (lf 3219847) (lf 102262098313274) (lf 17114325179))) (node (node (lf 1237127) (lf 12765696389844702937114) (lf 5637570588) (lf 17181491270)) (node (lf 15944730714125) (lf 7584211023) (lf 6442876958) (lf 15944730714125)) (node (lf 31339638464533) (lf 3178789) (lf 927836087681400876) (lf 31339638464533)) (node (lf 7047159881) (lf 2013495303) (lf 7516979290) (lf 7047159881))) (node (node (lf 10403045515) (lf 69825364451359) (lf 927843783054671900) (lf 10403045515)) (node (lf 10805772432) (lf 8523800663) (lf 102261024309278) (lf 10805772432)) (node (lf 94905178124558541550600218) (lf 3408193) (lf 6442893364) (lf 94905178124558541550600218)) (node (lf 1062963875027648652) (lf 9060384798) (lf 10738581518) (lf 1062963875027648652))) (node (node (lf 1812127763) (lf 130857387475110) (lf 113258019799068) (lf 1812127763)) (node (lf 12550774955) (lf 1711436586065690684) (lf 8322187294) (lf 12550774955)) (node (lf 8389107757) (lf 3440993) (lf 7516979254) (lf 8389107757)) (node (lf 62128917192783) (lf 9060483162) (lf 17181098006) (lf 62128917192783)))) (node (node (node (lf 7158066364012550996100) (lf 122060287959238) (lf 837764092583575580) (lf 999907979665588294)) (node (lf 14563942553) (lf 7584194661) (lf 963864884028997662) (lf 14563942553)) (node (lf 855780697633505422) (lf 3211529) (lf 94564442882092) (lf 855780697633505422)) (node (lf 175926021685304) (lf 3441021) (lf 102262903668794) (lf 175926021685304))) (node (node (lf 1187975) (lf 53332690034775) (lf 6711312412) (lf 17181638744)) (node (lf 17044242358287) (lf 17114718415) (lf 112155286749214) (lf 17044242358287)) (node (lf 34638441930775) (lf 3457325) (lf 94564443177004) (lf 34638441930775)) (node (lf 6107537483) (lf 8926216220) (lf 139646433362016) (lf 6107537483))) (node (node (lf 774698310208405636) (lf 14967029966) (lf 102261024309276) (lf 774698310208405636)) (node (lf 88255274378863047984037892) (lf 2105561) (lf 102262903357470) (lf 88255274378863047984037892)) (node (lf 104466155389082) (lf 3457357) (lf 963882476215304244) (lf 104466155389082)) (node (lf 100949364644900102929465414) (lf 9060712478) (lf 720660612706942996) (lf 100949364644900102929465414))) (node (node (lf 46732801187861) (lf 62129454227529) (lf 117656066375708) (lf 46732801187861)) (node (lf 90673421238059478307651620) (lf 14093884496544902529086) (lf 6443188254) (lf 90673421238059478307651620)) (node (lf 1548474) (lf 3285391) (lf 918836584605384762) (lf 1548474)) (node (lf 62128917192777) (lf 139647037456480) (lf 999887088542007322) (lf 62128917192777)))) (node (node (node (lf 1155205) (lf 53332287348821) (lf 94564442800156) (lf 14496825432)) (node (lf 50031738724379) (lf 8389501029) (lf 94565516541982) (lf 50031738724379)) (node (lf 1071961176328683662) (lf 3244301) (lf 1144008871808253996) (lf 1071961176328683662)) (node (lf 55531042086981) (lf 3359103) (lf 963882478765523020) (lf 55531042086981))) (node (node (lf 1187973) (lf 53332690001999) (lf 102258474139676) (lf 1187973)) (node (lf 52228882915343) (lf 62129454063665) (lf 6442893342) (lf 52228882915343)) (node (lf 3825655861) (lf 3424567) (lf 94565516967980) (lf 3825655861)) (node (lf 13893214411) (lf 8926494748) (lf 720660612170072076) (lf 13893214411))) (node (node (lf 3288473613) (lf 1585320401457315920) (lf 102262903357468) (lf 3288473613)) (node (lf 2751782949) (lf 1024123) (lf 112157702848542) (lf 2751782949)) (node (lf 4094124061) (lf 3277145) (lf 102260621656118) (lf 4094124061)) (node (lf 122609439662223) (lf 837764092583575559) (lf 720660612841160726) (lf 122609439662223))) (node (node (lf 47832447049751) (lf 892971) (lf 139646433181724) (lf 47832447049751)) (node (lf 130304812916909) (lf 141304358887647) (lf 8322285598) (lf 130304812916909)) (node (lf 4228341815) (lf 3482023) (lf 927843784262795322) (lf 4228341815)) (node (lf 114912791167120) (lf 102258473943068) (lf 855775199403425830) (lf 114912791167120))))) (node (node (node (node (lf 1204357) (lf 48933972369429) (lf 6040043548) (lf 12617777212)) (node (lf 3825410071) (lf 1958125) (lf 8322318364) (lf 3825410071)) (node (lf 11879669903) (lf 2105598) (lf 139646433361950) (lf 11879669903)) (node (lf 8523341855) (lf 3252619) (lf 102261024571450) (lf 8523341855))) (node (node (lf 319495) (lf 119311374549144) (lf 102258474123292) (lf 114361960628286)) (node (lf 12483518610) (lf 15906480301) (lf 112155286732830) (lf 12483518610)) (node (lf 3691421747) (lf 3326231) (lf 837764095402262572) (lf 3691421747)) (node (lf 5436416071) (lf 3539327) (lf 8322285652) (lf 5436416071))) (node (node (lf 1812062219) (lf 52232909938719) (lf 7516635164) (lf 1812062219)) (node (lf 1319064) (lf 679987) (lf 927843783054671902) (lf 1319064)) (node (lf 1531963) (lf 3244351) (lf 1144008871808630828) (lf 1531963)) (node (lf 114912724082885) (lf 102263641554974) (lf 846764700405825550) (lf 114912724082885))) (node (node (lf 11879456911) (lf 13134568226422340206660) (lf 112156629106716) (lf 11879456911)) (node (lf 11879653541) (lf 1711436586065690684) (lf 6040485918) (lf 11879653541)) (node (lf 4094074909) (lf 3318163) (lf 6443139126) (lf 4094074909)) (node (lf 1712209) (lf 113258758094926) (lf 999887088273571862) (lf 1712209)))) (node (node (node (lf 1204363) (lf 52232775720983) (lf 139646432690204) (lf 13154648132)) (node (lf 10805780629) (lf 1958059) (lf 837764092583575582) (lf 10805780629)) (node (lf 12819193999) (lf 3547567) (lf 94563637575724) (lf 12819193999)) (node (lf 17047216314) (lf 3375485) (lf 102262903619642) (lf 17047216314))) (node (node (lf 1368199) (lf 12765696388194831515674) (lf 117653515960348) (lf 118761215164496)) (node (lf 33537051025429) (lf 8523735143) (lf 8321925150) (lf 33537051025429)) (node (lf 11363464596172608782372) (lf 3195173) (lf 927836087949836332) (lf 11363464596172608782372)) (node (lf 14027399367) (lf 9059942428) (lf 8322416730) (lf 14027399367))) (node (node (lf 13624369291) (lf 69825364418591) (lf 102260219002908) (lf 13624369291)) (node (lf 2617548835) (lf 8523800631) (lf 102261292744734) (lf 2617548835)) (node (lf 94905178115550791936065562) (lf 3522881) (lf 8321941556) (lf 94905178115550791936065562)) (node (lf 1695823) (lf 117656804573214) (lf 999887087736700942) (lf 1695823))) (node (node (lf 10134659219) (lf 1908841) (lf 6040485916) (lf 10134659219)) (node (lf 1532075) (lf 208915598770236) (lf 139646433132574) (lf 1532075)) (node (lf 8389107741) (lf 3490145) (lf 7517012022) (lf 8389107741)) (node (lf 53331750395977) (lf 139647037456474) (lf 846764701211131930) (lf 53331750395977)))) (node (node (node (lf 106501) (lf 118761685827734) (lf 927836086473162780) (lf 13959954512)) (node (lf 1269787) (lf 8389533805) (lf 94564040146974) (lf 1269787)) (node (lf 1071961176731369638) (lf 3227913) (lf 94564711317548) (lf 1071961176731369638)) (node (lf 175926021685296) (lf 3473789) (lf 1035930177198932026) (lf 175926021685296))) (node (node (lf 1253511) (lf 53332690034767) (lf 7516618780) (lf 1253511)) (node (lf 34636696870935) (lf 2089199) (lf 113254932594718) (lf 34636696870935)) (node (lf 31339772698647) (lf 3424565) (lf 94564711612460) (lf 31339772698647)) (node (lf 6107553867) (lf 9060433948) (lf 139646433460336) (lf 6107553867))) (node (node (lf 918813498284261508) (lf 17047478486) (lf 102261292744732) (lf 918813498284261508)) (node (lf 56628540137507) (lf 2105529) (lf 927853678659469342) (lf 56628540137507)) (node (lf 1548349) (lf 3457359) (lf 6040485940) (lf 1548349)) (node (lf 100949364644900102929465358) (lf 139646903238686) (lf 846764700808478740) (lf 100949364644900102929465358))) (node (node (lf 83418980732527781374738436) (lf 909421) (lf 6443188252) (lf 83418980732527781374738436)) (node (lf 90673421238059478307651596) (lf 14093884496544902398014) (lf 7516930078) (lf 90673421238059478307651596)) (node (lf 12685099180) (lf 3375473) (lf 918836585008037946) (lf 12685099180)) (node (lf 62128917192721) (lf 94560953024540) (lf 140748227035162) (lf 62128917192721)))) (node (node (node (lf 1220741) (lf 53332287348761) (lf 94564711235612) (lf 999917875270238296)) (node (lf 50029859659795) (lf 7315693645) (lf 94566321848350) (lf 50029859659795)) (node (lf 1450033) (lf 3244303) (lf 7600896322462261133356) (lf 1450033)) (node (lf 98530627489893313900199942) (lf 3383707) (lf 113257214591054) (lf 98530627489893313900199942))) (node (node (lf 1253509) (lf 53332690001951) (lf 113254932594716) (lf 1253509)) (node (lf 34636696838159) (lf 13577312605488510992464) (lf 7516635166) (lf 34636696838159)) (node (lf 3825655849) (lf 3359035) (lf 94566322274348) (lf 3825655849)) (node (lf 13758980291) (lf 9060712476) (lf 846764700271607820) (lf 13758980291))) (node (node (lf 5435957261) (lf 193520556818520) (lf 1144016568389681180) (lf 5435957261)) (node (lf 7046766629) (lf 1040507) (lf 112158508154910) (lf 7046766629)) (node (lf 8389107771) (lf 3342681) (lf 102262098051126) (lf 8389107771)) (node (lf 8191291231262545068174) (lf 102262098051077) (lf 747685509140365334) (lf 8191291231262545068174))) (node (node (lf 84022336846697872777953286) (lf 909387) (lf 126450683084828) (lf 84022336846697872777953286)) (node (lf 6936768500368374268044) (lf 141304358756543) (lf 8322318366) (lf 6936768500368374268044)) (node (lf 4228341791) (lf 3359091) (lf 927843785336537146) (lf 4228341791)) (node (lf 114912656949392) (lf 112155286552604) (lf 11141382182) (lf 114912656949392))))) (node (node (node (node (lf 1138823) (lf 48933972254741) (lf 6442696732) (lf 999902482107449404)) (node (lf 5972893719) (lf 1941707) (lf 126452159528988) (lf 5972893719)) (node (lf 11879637135) (lf 3162371) (lf 139646433460254) (lf 11879637135)) (node (lf 69823216672799) (lf 3449251) (lf 102261293006906) (lf 69823216672799))) (node (node (lf 581639) (lf 12765696389844703002698) (lf 112155286732828) (lf 114362497499206)) (node (lf 12483518602) (lf 7584211047) (lf 113254932578334) (lf 12483518602)) (node (lf 3959857203) (lf 3408159) (lf 837764096207568940) (lf 3959857203)) (node (lf 7047028807) (lf 2013495301) (lf 117655261102166) (lf 7047028807))) (node (node (lf 5033385995) (lf 69825364451407) (lf 8321941532) (lf 5033385995)) (node (lf 1319056) (lf 13651140118577370775602) (lf 963872580610506782) (lf 1319056)) (node (lf 94905178124558541550665770) (lf 3350935) (lf 112155286749236) (lf 94905178124558541550665770)) (node (lf 130306155323589) (lf 112159246352414) (lf 855771899660582926) (lf 130306155323589))) (node (node (lf 14026940559) (lf 108202919607636519910162470) (lf 113256140750876) (lf 14026940559)) (node (lf 3959791659) (lf 208915598884924) (lf 6443139102) (lf 3959791659)) (node (lf 8389107765) (lf 3375457) (lf 7516880950) (lf 8389107765)) (node (lf 53331750412365) (lf 1144027564110495822) (lf 140748227002390) (lf 53331750412365)))) (node (node (node (lf 1335435) (lf 48934106488855) (lf 94561490010140) (lf 936857584882286662)) (node (lf 12416393365) (lf 1663147) (lf 927836086473162782) (lf 12416393365)) (node (lf 12819161231) (lf 3383707) (lf 963864884029079596) (lf 12819161231)) (node (lf 4228325425) (lf 3391869) (lf 1035930175722487866) (lf 4228325425))) (node (node (lf 1630343) (lf 104576584825607806998102042) (lf 6040223772) (lf 122059750096976)) (node (lf 33537051025421) (lf 8523735119) (lf 139646432870430) (lf 33537051025421)) (node (lf 11363464596172608782356) (lf 3162407) (lf 94564711563308) (lf 11363464596172608782356)) (node (lf 15638077641) (lf 9060122652) (lf 139646433362010) (lf 15638077641))) (node (node (lf 1155085) (lf 69825364353055) (lf 963872580610506780) (lf 1155085)) (node (lf 1351717) (lf 7986798647) (lf 1035930175722176542) (lf 1351717)) (node (lf 105016045559963) (lf 3547567) (lf 102260621656116) (lf 105016045559963)) (node (lf 44535523106831) (lf 9060433950) (lf 140748226936846) (lf 44535523106831))) (node (node (lf 10403094675) (lf 62129454243941) (lf 117654187327516) (lf 10403094675)) (node (lf 12550758563) (lf 2089087) (lf 117655261069342) (lf 12550758563)) (node (lf 68723570810925) (lf 3391845) (lf 8322416694) (lf 68723570810925)) (node (lf 62128917192781) (lf 126452897726560) (lf 855771900465889306) (lf 62128917192781)))) (node (node (node (lf 172037) (lf 999917878962077846) (lf 94563637493788) (lf 999913477223727184)) (node (lf 32437673631771) (lf 7584194637) (lf 94564711235614) (lf 32437673631771)) (node (lf 1071961176731369614) (lf 3260681) (lf 94565516623916) (lf 1071961176731369614)) (node (lf 4765294659) (lf 3506557) (lf 102262903799866) (lf 4765294659))) (node (node (lf 1384583) (lf 69825498701915) (lf 8321925148) (lf 1384583)) (node (lf 52228882915351) (lf 1958095) (lf 117653515976734) (lf 52228882915351)) (node (lf 93696104730989123407855638) (lf 3522869) (lf 94565516918828) (lf 93696104730989123407855638)) (node (lf 6107521091) (lf 8926265372) (lf 2097251) (lf 6107521091))) (node (node (lf 9961376916589078724614) (lf 17047478478) (lf 1035930175722176540) (lf 9961376916589078724614)) (node (lf 10846928731713944436742) (lf 1908953) (lf 963882476215304222) (lf 10846928731713944436742)) (node (lf 4094124085) (lf 3424597) (lf 6443139124) (lf 4094124085)) (node (lf 114912858267791) (lf 139647037456414) (lf 855771900063236116) (lf 114912858267791))) (node (node (lf 10000416900) (lf 893027) (lf 7516930076) (lf 10000416900)) (node (lf 103915728511147) (lf 14093884496544365527102) (lf 8322236446) (lf 103915728511147)) (node (lf 1548460) (lf 3408241) (lf 918836586081779770) (lf 1548460)) (node (lf 114912791199944) (lf 3489906716) (lf 114359544709146) (lf 114912791199944)))) (node (node (node (lf 1613957) (lf 53332287332377) (lf 94565516541980) (lf 14899478622)) (node (lf 50031738740763) (lf 7315693613) (lf 1144008871808172062) (lf 50031738740763)) (node (lf 7583703085) (lf 3277077) (lf 837764094328520748) (lf 7583703085)) (node (lf 118211393151171) (lf 3408255) (lf 113257214640206) (lf 118211393151171))) (node (node (lf 1253521) (lf 53332689936415) (lf 117653515976732) (lf 1253521)) (node (lf 52228882882575) (lf 13577312605488510992432) (lf 8321941534) (lf 52228882882575)) (node (lf 3825655833) (lf 3391803) (lf 1144008871808598060) (lf 3825655833)) (node (lf 13758980235) (lf 139647037456412) (lf 10738565132) (lf 13758980235))) (node (node (lf 5436219409) (lf 193520556818512) (lf 927853678659469340) (lf 5436219409)) (node (lf 7046832169) (lf 1007707) (lf 113255335444510) (lf 7046832169)) (node (lf 68723570860077) (lf 3359067) (lf 102262903357494) (lf 68723570860077)) (node (lf 8781587041621250719886) (lf 102262098051079) (lf 846764700942696470) (lf 8781587041621250719886))) (node (node (lf 84023517438318590189256710) (lf 811083) (lf 7516979228) (lf 84023517438318590189256710)) (node (lf 8707709976289488486564) (lf 140754603065566) (lf 126451354222622) (lf 8707709976289488486564)) (node (lf 8523341883) (lf 3391859) (lf 1035930175722389562) (lf 8523341883)) (node (lf 5839167571) (lf 113254932398108) (lf 11812470832) (lf 5839167571))))))
set_option maxRecDepth 524288 in
private def p10709 : Prog := (q (q (ReplayFast.packedGroup 6 0x35e0c38329074a0a02010c31d0041033606680d680630cbc01840fd81fa0a2408141d783ae07ea1aec25104490cae0d2819c80870f5c1ea804280eb009c33a4017802e01d2112c2b30605042e1288650820b09441ae40a5859a060c09d80a507150116082810b05210106020822480430114010431f84020caa03ac317063e01d2046c08d019501de03780768cdf026c332c233040608a2331c0990b090dbe0da822a86cf05e418140e782f6039c1b38194845f080c11742f1859a0e2a0f0c66105e1034606881e0869f0b8c1b9819a86570d7c0cd431183d60a54171836f072d006606e8018858f06841094273847209720f0c12d024a0b1a0eec4450335072e08f8190830f061c06041c9852a198a030c34f06ed01560b082e480a7057417240498092018402980550cde04460dd82b704e103660e582870391029e088827080ff0cbc192402583ba078200cc0250032033405380d906220cac183827300fd09c61528664814f0064138826f014d19d60d383148ce70b3c1b08671852a059c17240ff850e0a3c07f466f8092018402c412d824a04ec096466d82ae058c0b284128123024403c466b8096028a2e3c0b30b8d19a609d812500e604ba1adc18106b515f60c08356874703b40a94221862e08821adc07b05a204da110c35b044104de09d8125026d09d61d1839705ee09d417142e1813e05f417045778afa079c2bb4667818a00342fa42e182ba0b82134c2b1034209a208bc27b05c903a607481168ccb03a41484643813e053214dc29b054615022b5c0990ad3080411442cf82ce190a13fc27f044d098e13182cf062505c60b882e6842301ec16881ff042105260948148866f0bac0a442c7866e0b1a25ec1bb04a50d5e25e83570ad608e42b4435786ae031430f466382da0b9231dc14f00190abe12782ae86af15a411883568adb0a6c171435786ae12f22b3c2010c750abe0c282ae86af159c2b783570ad918ee13c863b044e0e7c13e82f086af080414d82e3071a0e6c1ab466186860b9232dc2e50cb318dc0a4429d84360e42069c29d01a518f61cf81bf05e911161b982e48723196c13cc1bf061209e21c4c1b305d10e1e10d825c86af0d5c114438385420b8a1bdc2a106ca0de61b982e286df0c2c12f4365840606cc113419b836a089a069c19b01a50d7615982fe86af026422241dd8516077217ac1b30c7109de16d827684f30b6c13c42e185b618f20a5c2e102950ba616f865885bb0b6c174426785ba0bd2132c26304cd034e130826480ff00640694051802a014203ec02300fd015e011807c8043008402b40d9804a036206bc02501ad01d600b8074833b009c0ce434f87220dba19bc34f066d0ca61a7832886a30dec1bc4335870e0cd21a3c38706ad0cc61a3835c865f0d1c1a8431986ca0cc2000c38900010c461c4832e858f0e0c1634031863200c2183c31100610abe16e82ae828f0b840a3414985c205220a6c2e102990b8e16d82e285f30b7417c422b85be08aa117c2df045d089e16f822684530b7c114422d85be08b2040c02b0101015600d805480ef007403b406d803a01b202cc02900b105be16d816e80030c1c000429f853e03440794217805e085a049c0930195197e2f885e30166172a1c7c0070012028a187c30f071d16f614d82e585b60b92156c18505590cce1bd8332873b0cb41c94385836a18e2173c2db05cd03de07b829086ab0dec1aa43818b7a02ac2f642ad85b60ab417240e781ce05641be436783f20d221afc35f073a0d9c12d4315870a0c54018437f87220dfc163433b841e0f8a196c38706750c4e1c38381058d029e01880d3065a0c4a052c63503210036053800d0149052e073815f029509e613c86388cbb05b430242e9854605ac174464b856a192a1acc38706b10dc61bd83708cb70da412e463783f20e321bec2e102f60df21a0c2e102fa027c31b814905060d0232cc2030466089a32bc2e1013e08e4115463782fa18da187c39106d10b0e18782c2862f0c5c018465585520bc2184c309071d194e07682908ca3062c15a830287370e741af42c385be08ac114827d05850bde16e82f6855f0abc17b436d832a0d861c7839106950bd616682f4861f0b6c1cd839f061e0c241c683610ca10c2e185836c8ca308ac13cc27905c50206038808085e70d7c187836704bd084610d8210855b0d0c16e82c9055a0bca327c2b1034209aa326c1bb067d0bb615082ec8c97062c180436386160d8a0dfc39106c106f60df81bd00250b0e16182f086a70dec1a94649857e191e1c7839106ed0cfe152833e8c8b0aa41c5c2dd05e50d0e1a1839a86fb04a40a342f185ba0bc21b9c35f06870e741c6431786e60c5a03cc01d00f10cfe075829080a7006c029432d87160cb219ec33f07220c9a175c2db067a0d0c187830b071a0d8c115827905d50d06162822c85030b74166818705f109de13b82eb071a0c3c19e837d028e0a04163427784ee09ec163814707020e1c1a0406d80da01da112c03f044907e61ce833c83ef07dc02081f88c8704ec0c9434d8436096a186c30d069919060628604818301ec060416f854605bc172463f87220cfa31ec14b04f60b9231dc2dd06be0d841878309071a0e7c171827505e1054607681508c730b7c10082268c6f0b7c04f814a8c6b0d24063c39d07350316062803f018d) (q (ReplayFast.packedGroup 6 0x18da089c295022618da142c3050c450a0611a831e84ff132411a84c484cf099c13f8483049611d213fc239048211ea135c1650cd100f611c803c84cf10142068237080d07a6166842283cf17c42f180b70c3d020e04183ac80830b4c020862281f708c42c740f7818a188a05ec60b0bc602f42e540bf82b605b40b48528816303ec07b4093812602fc05885d2815f18142df80af0be102d62f1860b016a17c20e8c3fd03de101a098c1e903ce07ac22f4101850e040208dc6170b920744307403b816a17b2002c0050076170c05e85da81db04c42ee40b381da062c08d40838bea173c05985e6804f009c04141598cda10940ac840e817f02b405785b881270e042ea403b800a02e405a85c0803f024c01d801e8127170c2ed80bf0be501060208092848f0ad418041a983d60bca0bec2f108b1048e0be817b07f1000e001833e81cb039407c8122810f01ac0d48086845708ac203832b099508ae115866308a508ae04b809f08e9079e0f781e708d107a623f846503d2119a0dec1bd0aee16420dec2470aea07ac2b8408d85120a1404641b5844e06cc11484490132130a042c63f037e026c1408229050602120a9c24106c9050e0a1822b0a89050e29c85350286054c29882510a5a06d420e41538a86080c0a18231037a1494076818b083a054c0b6809504520d8c1cb828d05c906f629a854302ba0a3402981bd071908ae29a841d045614e212bc12702ae051a115c22b073e06fc24b85670a5d08ae11b857f0a29050e2a1814302da10720a1c1430ca214920a1c543092e14540c08129028614d210fc25f061e0b920dec207092d06d624b81b50a8214e40f581ac826f060409282df040601ec1bf8339026d06b611c809905e608aa0d1c38d00a5037e15084450711021e04380de832f08dc1b2826706ad05360c08194810b0b140a64003800606f2009c0030025015e042805681b7068c0cb40cd81b603320c7c2df04fd04660c785fe819305b410f405984ae016406183c7006a00cc1e880c903de185202cc25700b206b41f083f107d600a4017802504620aa415b811903ae05e413583ef059213cc1f4425780b200bc01481bb023106b61eb80c3806a00cc014802b01860e3c32f405984ae06b402c41cf806a00cc06441ad806a00cc06481ad0c3d019601780290c2e17340e7861280b3095c1f983ed07ce08d401780290ba1011603280590376011210fc16702d6103a018c027043e086c018428b810e01f2123c1ef03d215ea103c39b03f20d020afc65506860c4a011c2a9057d005e01180168183060406040a385e60e2201ec6570506057a01dc0bb0166179200fc5cd016e170200ec15d0c79006e2f782fd0be500162f785c70bc1000e001803d0076091c1d84003807a00ec00280030196007c051801d003602aa00fc28b076e00f401d80cb075208e41dd83910432007400f820685170ecc01e803b048f032c00e801b000a000c05180ab8bb202ac2f842078c1a081c2ec40e782b2039a0ebc02d00520a3c145811a835b06b4125824f07c906b61e48247079d069e03381ad03ad066e0cd8450833b0b3421d4197832e0672041c1a7062d005e041801684470bf412b40df80fa0c94198822280eb037c03a408d805200b408d406380c602320a1c09f04720cda047c08f0285174631785d1039e18a233dc2b30376078a321c033007207f21c1c30907050d7e0f7835f07110be606285e085970b2c12682f8820704740814639871a0b9231bc29505c916f60c0867282bf027c32182c50451052e0af814b0c6e16f230cc2390b2b182c2c7c62305fa187a02fc25f061e15b202ec25f00be017407a4589830a060c1fc457f8306099a2b5c249070909d631c836304e90e162228384841308e42f941ff83fe086c104436585520bda122c24506c90b8e33d82e2854f09bc153434f840208d41a7422d845a0dcc1c144cf83ee186222bc5950afe163c26784570cf20e341cd85890acf08e42b54387847a0e1a1b7c1eb052a096c18782e2848707ac12f419b846e159a068c16301a1045e1018243033501a604d823506dd005e034801681df057431f8309022e0df2007c0ef001d0af615581eb05790a9e15382bc8cb3057432c82e68c7b056c0ab8436858307ac16044f38c7a0be2195c09b09e50c4e14a82e2806300c4195427f87260e34189839b04fd0de61bc83848cf70dcc2b4453d8cf614f40b6841a8cf705ac0b48480860f0aa414a83068cf305b41734653856a194a2ddc0990be90d861b08192816302c42dd41518316054233bc181032519d611a838484ef04a413b4149812e052213bc1ff04ed053e0a7860a815702ac2df414f829e18120e5c13b039509de16882768cc307e41cd815d068109ae016802f04d5040614781008c8f05b422841cb85ba0d840e5418f831e182a0e5c16b0395081e103861a829305ec0a440e7823e039a1eac11f03290e2e04b809f08f10cbe0b284ac8653062c1d1422d840206cc116431d813217c2007c00f02a50c4614c80f48537060c14d42c3830a092c17b404d809a028a052c24b01320b0a008c2a902c6047c052400f801e004405143078cc20e2a0eec23503b9035e12680d685e308fc188429d84660a7214dc2a905e10a3614a829a8503026c11541878352017c1834119856e077a089c6470581040e08c828d0225) (ReplayFast.packedGroup 6 0x7b40f7839b06160c341ef83dd04ba064c09f813d04420bd42c54033854215740f78259043d00b6150802d006605b406f8035043e00de0f7858a806b00b4019816d01be08f42644033805a11640518450805b05a415f81590b0900ae15a82ff046200b4082802b098e00cc264402b805a04140158581018a00342dd844e8057070401a855b0b0e0984015854f0596009201ac2b505fe08c4019c5b706f600aa017c38306d100b60e080c5037a133a015c55f09a61544099858c805317bc05685d6804b158c2d08555004a11b40b8834a804b11b42aa813b02ca19dc272401f804a102c00b840d003e0e34063857f07f1009600b8266803f06941734017834a005a00cc129028d005e204801707ea102c00c8179038d00660b4840b002e0fd41518019044a094420282310806037c17283fd072a0e4c1c6839706660d1c1cd830b05d20a0c20081ff069a06640f280d90812013c08f80f480330ffc0b4801707ea102c204811f055607ac089401788160fdc204867107260cb419a839506a20a540b4802501e20e9c1d583f9024a04ec096812f0ca208c4014801907fe005c1b740198462102c0858111080a007c201401781120af416080dd0356048400c801704420b4409c4029804a0fdc20584090ca208c40c5813b0ce20e4c19a8125025e0e5c185829502d200a4102821b08060d7420281dd07fd00a60b4840b06de096c1ff811103a100961fd840b056a0fdc0b98409052a18dc1ca8393071a0e641a9833503f20c341fc817b027604b41be8191019e0a0c08e80fd01fe013c13883fd03a2070a002c3ff02d208d42024003800a000a00fc37b09b6059c173838d0736045c26a800900170b4404140098012002c1fc401384d2068416c8212801305a412884b70972002405184b2801312e412884b7040608c425f8169052a0f041e182ef03820444245816b023e0b741ca838d072e0e64199839b06160c3411482e9050609f402380f306220174143811301ba07cc10e831506360d141ea805100120622005c2b309720c0c004818b096100260a280078136003406285f0800b030c0b48009005200bc0168007004a001400583e303d6073c08d400b805200bc0168007004a002c119823b07c9002e0028041005200bc0168007004a073c032400981860f42003c005018605a41e883cd005a016402080cb00560bec0f780a1078d001604680c3006a00cc01b8039000e010c1e280c302d2001404283ce800f002400380050152073c01680c307a205a41e783c50796026c00580b303d617da005c02d0012001c00580290026085c00f8219050100b606183d1006600e40fd808d00aa06fc0f280c3000a00d40168029006e0f4c02183c505520584081811280ab030c002815b04a20f440b483d3078a0f3c1e682950cde0dcc02a408d811a073c14241bf839e00cc01c81fb0c86188c0178029060a0bf433d402b805e00ac107862c80cb00bc01586130bca1874032833a831f0a4c153401f805200ac00f83c881b706fc117408d83160232065c02f0056036a059c251079102360eb808d0ca50286017802903be094a041c671024a063a002c3bd000a0efc1dc83ad010606141b2839f061219c41d74083875a00141df824b0769001601a80330196020c0168029056a02cc0048007005200ac05083ad000a0bf400f40838012001c014802b0c96028404142c185560b02034c1eb00d208d4179428f85ae09a212cc15d02da10ea122c17b0252026c32c415b805200bc147867b0c85007600e812b82b604ac22d415b8256059c0ae842482b30564122403d813e08e4175803d06c60e5c1704149830205ec268409782b6025c0a4833d018105a62558407097613e427d81c907260cd4135830e81c3118c224809f07f9021e1068259010d009e070802682c70a8c17840c982d2058c0648436842f00ac10b430f89ce155c2b285a50b7a168a029c29500a50bde11f825e829f118426b80c50b3202642a9830f0c0a17c40b982f7029d054e0a9863507a9021611b8084861f059c2cd42f783021582140c1eb05010a460c1848a838f05ac16e811f06d907160e381c505210b2e0b3818106b60b2c19c857306120bb2178c16b07090b4e22482f508990b2e0ae82768593026404d84d2858b0a541248378834705740d1428b81320e2c2c64207873a0d6a0d1c2070345084632282cb058906961fb8167081504de0b6832e826b08f41084031834a00c2099c2d1026d03b609a813301d904d609a85e083bf12f40ef403b8c0600ec2ef4135826a17ea009c28f00260092095c165051503e615b80f902550a2e0ad816d0aa1087610e825c810b056c04240a3846607bc051420f8c4e083c2f4418f840608cc0c7415986c60e5c17640b78bda02dc2ef40bb8b8a02ec2f6412b8c02176409585f882af055c0ae81670945036e31985eb041e18aa03fc5f10c36178c0ac86110c1a01ac06d807f05150b16166843e82b3178c308820f0c35055e2698157095902fe05f8158857f05b40ae8452856f046430042798be202ec2e5405b8bfe016c2df419f8482067a13ac24b030a09d413c827d073e0bda147c029005e0092146c30905cd0a261448239047e1672144c4f5046a13820bfc67509e905c61848170810b02140bf839f032d067e11b84f481ef0c1407b4013833e004a143c2950c92))) (q (ReplayFast.packedGroup 6 0x12b402b84be802f055c00f8173001a031400b85ec80af080c16f8111093a016427e405180d6007a027c2b50065010e135801e807b091400f403185de03da013c03705cd0006000804f004e14fc18782750a65009e0008079009e00dc02b828d073e10840c28196800301e402b804f006e00040138239051a0da412f8043083d009e187853b058a14aa000c001000a105c02b829d02161062000c057009e009c14a81a30a46147c02d851d00020142013c0370a4e00f429d4001839a015c0278037052a18dc0d18395071a0e5c1cc852307b60f6428f837107360c2c1868239053a19dc0a6807505c60804113827304be148409f813d05720aec04e81b1036e061c1ae8251004e00c4000845701aa099203ec0c50c320c3a03cc0c502ee1972027c04f092101d60fa825e809f015c0278493053a05a2027c04f052a126a027c169092200dc027849f00ae0b941c982db04020d3c247810504a2014403a8013093101d6131865102521232027c037009e014416683070935015e284805707320c34028813b006e19dc24a4057806e18dc29b403f80ae18c201ac239006900de0b68167007d005600a82790c3d006e03c830500ea11e4002801f047200dc091807508f201e400f80c5013e003400d407980ea00dc00f838b0ccd01d601b815d02e6190201bc00508b201e400f845b08aa114411c856d071a0e6c01b81bb05a500de228845b08aa15b41c6839b00f201d422e8397061601f41288037003e08e410181b50566031413880bf02ea181203ec07900ea117400f84510472116c00682b3060605e4062825f038e17cc0f784130222038203cc44b003e05f422d407588b611340ce819a806700cc11883028067007c0b4803300d7138c25a84df02da0b9c1c9833504d6129a019c0330cf20e341cb839b0616097c0f5817f09d100ce28184eb006613da033c3570a0613a4277805504ed01962b9844909860034062831c80c705cc0084061847216ca02fc28902d216ac124859e80bb005432f40518a26145c030805f00ba031412880090822144404c810b00a1018628885190a3601841c6856d0285018628c848b07360294208405f8a1e146428b829500ba002411e851108220264171850c80bb142c0f5848b00ba0e5c18582f680bb14640e4841080b708e4019405984c20162025c21b04660d7a010c1eb03aa074c025802080b30b4406840578c5e0bf4312405582920d5a029c26f01a601840c74051801a0822027c1850521012e16080750579011e11a8242808b04dc00f404383d6105201fc437086a0014217803f087208dc0f4815e807f10ac002803f085a10d421b8313072e0c2c1c3801e807f10dc002803f085210d421781eb046a017c219403f803e10bc01f8427086e10d414b81a30216109201fc42f06ba05e421b801f0216109404f8111081e052c21940298052180a016c28f058d009e32781a10562043c0f140238096011200ac0490029005e1458022802b005402185f0802b010c00a82d50c4500560138043002a00b401f801700da08540ed82230c45009e0218015005a03ec12a40158086180401f861b0116005c016806d0bc601ac30f81e7008e083403e8615064216fc00a81a70c22013c0d78109004d013e033806d03ce07f40fd81cd03b201fc08681c4804f188402d8026808f178c30f81e7010d00fe0488016805b00b400b803f01c6023a01fc02d020e010c15b402d808e00fc016404780f2005a016c017008601b401682d50bc601ac05a85fd015e1804076805706460c6406685f901ca0462021c063002d00b600b80630c45008e16484f6802f03140554011818a1822002c47f09020a54008863902d2001422984810cc211d2008c005057e1202002c4810886005c20d800508de101c218820702dd001600b841b08fe00440858475061e005c20d848108fe0a54233853d02c615ac00240118022120a00bc017090611fc0118480802f062c22184310276120421880eb088611fc0b3867107260e6415a8335065a0c340968017019e0d6c0c0846f0322042c08e802d01d2045423280490202029a011c023086101060a08192805b01040e0802c8083070409840238ce20e3406382a9003e0b0c14d84408023007c01182a9030a00441a480c7042100460208043002210da021c4470083061408f816b0329008e011804104de121400f8041053205ac1564041803e0104011826d008e09a4021816b08fa06140a94047808210f40088428808711ac13484868083007c15783a106a2047c14c82c1049e0aa422182cd002203c406481e1086d008e2c48299023e008c1ba80c706ee0c241b282dd0902090400f403788e2113c239815d006e10fa01cc2b30c9900de0bd8473006e0d840294037827610b2019c1a90ce900060db81b9000100be017819f0b5500be11b824b02d100ae0158597005e07bc015845b0b1a06cc0d684d2805f164c015c02b061e1614115822c805b07dc062861480570ad40178231060605e4019802b09a2002433984a2805700bc11c8037005e08e40168581005e08e4015823100660a8400984570072191c1724039872a0d4411c82a10b160a9c2c3403384fe08e411f8578805f070401981bd005d00ce016803304a2160c01ac1ef005f00bc12f4033856a0c0c0bc802d054200cc09582ed043e0e341cb839903e2) (q (ReplayFast.packedGroup 5 0x17b405c80490b890026062801d0c0e0bf40c64007803a0042002c01b000202dc05d806d0092024a000c005000e00040018031095e19c41c983350982010c2764001800e00dc000830500c5000600484a3000e0ad4258800f0002072c0058366801f0024015806502d2001c2518671072e0c2c08884c9008e0142005c00902d2001c2518671071a0e6c1ca835106660a5401b811f0582014412884c9098e0ba4141829f09990026004800702f603bc1a5803d000e0b3c2544009801200c42604009800a05a425081270782001c01b82950ce200241ca838d07320144027835506a207e418682ab02f20b0432d825702420a0c0208021046a12e2003c005097e004c25682cd0306191409d83a5061a01140c94003831605440bb8651000e031400782a500720e8c12382fb000600cc16a8071056e008c05e400782a205541778005000e0ad4181823102d2004c01f8033052a002410f81ef094a053c00584d8800f0ad4062860b030200141808007002a02d416a806d01f1005600a80bd0cd60b5403780f8802b01c416a804d01620ada003c54b0a92153401a8546800b03dc1ab8015000e00140c0807c802b00142744007804a00160038015004e0e4c00b82db06ae04a400284ff04c6080427a4005802a00b40178007000a009c1c681f906ae005c01b814500aa006413d801f00a20d3c27a403f86ba00ca017c007002a00dc0178016805b00540188504802f001c01b801509a2005c01f80950651005e00382e7071a005c00a802d0a0900fe00a84f5002a001c00284d105ce0e341cd86650ad213bc02f810b002d005600380370c82001402582390462031401f801508ed00fe0028053009608e401f85a7051218ec1ae4053802e012e07b804b018a163a025c57d018a182a01fc005043608f412e836b06b204d41ab402f828a019a016c0c70afe0d5a002c169000a03142ac80730bb201dc036805c803f0944016400781ee00bc00f800700ae03142ca81810add001e2448597000e16b2017c5ad0a0608e42d8401f8ade140c2d485b1047a007c01785b50b5201ec0c5803f03020be201fc081065100be2d685a9049a122404c80c101ae0c9c13e80da803f165c04b8488802f00bc2d780610a09004e00985068003000424e40138a06005c26e801300ae05a427880a309ed004e25f801709ba140c269817b02d207bc009805103ee13dc11a803e8027140c00b84dd09d6007c0b481ef020a0944009850100a613f200fc4eb002e137428184f102d2012c27b4017803e12fc00b84f100ae134c0b4850301ce1274088805100d213da02bc2b50316042c019401789ee082c00b865104a6) (ReplayFast.packedGroup 1 0x40628003050900060068173018a00740028007018a007400d8001001200ec03680930052))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10709 : (runProg 5 (evenMask 217) (s10709,get4 s10709 0) p10709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h64 h78 h79 h87 h91 h96 h109 h112 h120 h122 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u110 := (R (R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112) u126 126)
  have good : Claims4 f s10709 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u57 Z2089 57),(R (R (R Z4741 u78 78) u79 79) u106 106),(R (R (R Z7440 u16 16) u46 46) u110 110)⟩,⟨(R (R Z545 u79 79) u91 91),(R u53 Z2732 53),(R (R (R Z4887 u78 78) u112 112) u126 126),(R (R Z545 u79 79) u91 91)⟩,⟨Z1125,(R (R Z3259 u123 123) u125 125),(R (R Z5049 u79 79) u126 126),Z1125⟩,⟨(R u32 Z1559 32),Z3837,(R Z5551 u109 109),(R u32 Z1559 32)⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),(R Z2266 u60 60),(R Z4767 u78 78),(R (R (R Z7484 u16 16) u46 46) u110 110)⟩,⟨(R (R Z646 u78 78) u79 79),(R u53 Z2761 53),(R (R (R Z4937 u79 79) u90 90) u91 91),(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 Z1202 32),Z3427,Z5106,(R u32 Z1202 32)⟩,⟨Z1808,Z3884,(R (R (R Z5766 u106 106) u109 109) u126 126),Z1808⟩⟩,⟨⟨(R u68 Z170 68),Z2411,(R (R (R Z4805 u78 78) u91 91) u109 109),(R u68 Z170 68)⟩,⟨(R Z728 u16 16),(R Z2883 u64 64),(R (R Z4965 u79 79) u91 91),(R Z728 u16 16)⟩,⟨(R u32 Z1406 32),Z3593,(R (R Z5179 u114 114) u120 120),(R u32 Z1406 32)⟩,⟨Z1924,(R (R Z4061 u79 79) u91 91),(R Z6902 u16 16),Z1924⟩⟩,⟨⟨(R u68 Z361 68),(R u57 (R u53 Z2512 53) 57),(R Z4840 u78 78),(R u68 Z361 68)⟩,⟨(R u4 Z990 4),(R u57 (R u53 Z3123 53) 57),(R (R Z5008 u79 79) u120 120),(R u4 Z990 4)⟩,⟨Z1510,Z3735,(R Z5445 u91 91),Z1510⟩,⟨Z2028,(R Z4488 u112 112),(R Z7193 u16 16),Z2028⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z2157 u46 46) u58 58),(R (R (R Z4747 u78 78) u79 79) u120 120),(R (R Z7452 u16 16) u64 64)⟩,⟨(R u4 Z561 4),(R u117 Z2741 117),(R (R (R Z4899 u78 78) u120 120) u126 126),(R u4 Z561 4)⟩,⟨(R u87 Z1163 87),Z3331,(R (R Z5080 u90 90) u109 109),(R u87 Z1163 87)⟩,⟨(R Z1579 u23 23),Z3866,(R Z5561 u109 109),(R Z1579 u23 23)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R Z2318 u46 46),(R (R Z4788 u78 78) u90 90),(R (R Z7827 u46 46) u110 110)⟩,⟨(R (R Z650 u78 78) u109 109),(R u53 Z2808 53),(R (R (R Z4944 u79 79) u90 90) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u57 Z1248 57),Z3467,(R Z5113 u126 126),(R u57 Z1248 57)⟩,⟨(R u4 Z1836 4),(R (R Z3974 u78 78) u79 79),(R (R Z5812 u120 120) u126 126),(R u4 Z1836 4)⟩⟩,⟨⟨(R u65 Z202 65),Z2416,(R Z4814 u78 78),(R u65 Z202 65)⟩,⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R u57 Z3010 57),(R (R Z4971 u79 79) u109 109),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1470,Z3614,(R (R (R Z5319 u90 90) u91 91) u109 109),Z1470⟩,⟨(R Z1972 u110 110),(R Z4080 u79 79),(R Z6940 u16 16),(R Z1972 u110 110)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z2660 u113 113) u123 123),(R (R Z4855 u78 78) u120 120),(R u1 Z389 1)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z3182 u46 46) u64 64),(R (R (R Z5017 u79 79) u106 106) u120 120),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u32 Z1514 32),Z3759,(R (R (R Z5484 u91 91) u109 109) u120 120),(R u32 Z1514 32)⟩,⟨Z2033,(R (R Z4564 u106 106) u112 112),(R (R Z7279 u46 46) u110 110),Z2033⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2212,(R (R Z4753 u78 78) u91 91),(R (R (R Z7470 u16 16) u46 46) u110 110)⟩,⟨(R u68 Z587 68),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4911 u79 79) u106 106),(R u68 Z587 68)⟩,⟨(R u87 Z1174 87),Z3351,(R (R Z5094 u91 91) u109 109),(R u87 Z1174 87)⟩,⟨(R (R u32 Z1628 32) u64 64),Z3875,(R (R Z5568 u112 112) u120 120),(R (R u32 Z1628 32) u64 64)⟩⟩,⟨⟨(R u4 Z158 4),Z2401,(R (R (R Z4792 u78 78) u90 90) u112 112),(R (R (R Z7839 u46 46) u64 64) u110 110)⟩,⟨Z669,(R u117 Z2844 117),(R (R Z4952 u79 79) u91 91),Z669⟩,⟨Z1346,Z3505,(R Z5159 u114 114),Z1346⟩,⟨Z1871,(R (R Z4010 u78 78) u106 106),(R (R (R Z5848 u112 112) u120 120) u126 126),Z1871⟩⟩,⟨⟨Z250,Z2444,(R (R Z4818 u78 78) u109 109),Z250⟩,⟨Z882,(R u57 Z3015 57),(R (R Z4975 u79 79) u120 120),Z882⟩,⟨(R (R Z1495 u89 89) u125 125),Z3651,(R (R Z5338 u90 90) u126 126),(R (R Z1495 u89 89) u125 125)⟩,⟨Z1995,(R (R Z4108 u79 79) u120 120),(R (R Z7031 u46 46) u110 110),Z1995⟩⟩,⟨⟨(R u65 Z424 65),Z2672,(R (R Z4872 u78 78) u120 120),(R u65 Z424 65)⟩,⟨Z1076,(R Z3232 u64 64),(R (R Z5027 u79 79) u126 126),Z1076⟩,⟨Z1519,Z3789,Z5521,Z1519⟩,⟨Z2045,(R (R Z4660 u112 112) u120 120),(R (R (R Z7303 u16 16) u46 46) u110 110),Z2045⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z2242,(R Z4759 u78 78),(R (R Z7478 u16 16) u64 64)⟩,⟨Z603,(R u53 Z2757 53),(R Z4916 u79 79),Z603⟩,⟨(R u87 Z1180 87),Z3359,(R (R Z5100 u91 91) u126 126),(R u87 Z1180 87)⟩,⟨Z1712,Z3879,(R Z5672 u109 109),Z1712⟩⟩,⟨⟨(R u68 Z163 68),Z2405,(R (R Z4798 u78 78) u90 90),(R u68 Z163 68)⟩,⟨Z719,Z2869,(R (R (R Z4958 u79 79) u91 91) u109 109),Z719⟩,⟨Z1365,Z3574,(R (R Z5172 u112 112) u114 114),Z1365⟩,⟨(R u53 Z1891 53),(R (R Z4036 u78 78) u120 120),(R Z6733 u16 16),(R u53 Z1891 53)⟩⟩,⟨⟨(R Z329 u79 79),Z2459,(R (R Z4822 u78 78) u120 120),(R Z329 u79 79)⟩,⟨(R Z940 u23 23),(R u124 Z3095 124),(R (R Z4994 u79 79) u109 109),(R Z940 u23 23)⟩,⟨(R u32 Z1502 32),Z3719,(R (R (R Z5399 u90 90) u112 112) u120 120),(R u32 Z1502 32)⟩,⟨Z2013,Z4133,(R (R (R Z7078 u16 16) u46 46) u110 110),Z2013⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R u53 Z2724 53),(R (R (R Z4881 u78 78) u109 109) u126 126),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1113,Z3237,(R (R (R Z5038 u79 79) u112 112) u120 120),Z1113⟩,⟨Z1553,Z3829,(R Z5534 u109 109),Z1553⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R (R Z4736 u78 78) u79 79) u91 91),(R (R (R Z7407 u16 16) u46 46) u110 110),(R (R Z2080 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 Z2095 57),(R (R Z4742 u78 78) u79 79),(R Z7444 u16 16)⟩,⟨(R u4 Z548 4),(R u53 Z2735 53),(R (R Z4888 u78 78) u112 112),(R u4 Z548 4)⟩,⟨Z1128,(R (R Z3263 u123 123) u125 125),(R (R (R Z5052 u79 79) u120 120) u126 126),Z1128⟩,⟨(R u32 Z1560 32),Z3841,(R Z5555 u120 120),(R u32 Z1560 32)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),(R Z2267 u60 60),(R (R (R Z4784 u78 78) u90 90) u91 91),(R (R (R (R Z7485 u16 16) u46 46) u64 64) u110 110)⟩,⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R u53 Z2762 53),(R (R Z4938 u79 79) u90 90),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1234 u96 96) u120 120),Z3428,(R Z5108 u112 112),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u4 Z1822 4),Z3885,(R (R (R Z5770 u106 106) u112 112) u120 120),(R u4 Z1822 4)⟩⟩,⟨⟨(R u68 Z174 68),Z2412,(R (R (R Z4806 u78 78) u91 91) u112 112),(R u68 Z174 68)⟩,⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R u57 Z2921 57),(R Z4967 u79 79),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),Z3595,(R (R Z5181 u114 114) u126 126),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨(R Z1948 u46 46),(R (R Z4063 u79 79) u91 91),(R Z6917 u16 16),(R Z1948 u46 46)⟩⟩,⟨⟨(R u68 Z365 68),(R u57 (R u53 Z2518 53) 57),(R (R Z4841 u78 78) u109 109),(R u68 Z365 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R Z5010 u79 79) u126 126),(R u68 Z1004 68)⟩,⟨(R u32 Z1511 32),Z3739,(R (R (R Z5465 u91 91) u106 106) u109 109),(R u32 Z1511 32)⟩,⟨Z2029,Z4520,(R (R (R Z7198 u16 16) u46 46) u110 110),Z2029⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2189,(R (R (R Z4749 u78 78) u79 79) u126 126),(R (R (R Z7457 u16 16) u46 46) u110 110)⟩,⟨(R u4 Z566 4),(R u117 Z2744 117),(R (R Z4906 u79 79) u91 91),(R u4 Z566 4)⟩,⟨(R u87 Z1165 87),Z3337,(R Z5091 u91 91),(R u87 Z1165 87)⟩,⟨(R u87 Z1594 87),Z3868,(R (R Z5562 u109 109) u120 120),(R u87 Z1594 87)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R Z2319 u46 46),(R (R (R Z4789 u78 78) u90 90) u106 106),(R (R (R Z7829 u46 46) u64 64) u110 110)⟩,⟨Z657,(R u53 Z2809 53),(R (R (R Z4945 u79 79) u90 90) u112 112),Z657⟩,⟨Z1302,Z3488,(R Z5141 u112 112),Z1302⟩,⟨(R u4 Z1838 4),(R (R Z3975 u78 78) u79 79),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u4 Z1838 4)⟩⟩,⟨⟨(R u65 Z212 65),Z2417,(R Z4815 u78 78),(R u65 Z212 65)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R u57 Z3011 57),(R (R Z4972 u79 79) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1471,Z3615,(R (R (R Z5320 u90 90) u91 91) u112 112),Z1471⟩,⟨(R Z1976 u110 110),(R (R Z4084 u79 79) u106 106),(R (R (R Z6942 u16 16) u46 46) u110 110),(R Z1976 u110 110)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z2665 u113 113) u123 123),(R (R Z4857 u78 78) u126 126),(R u1 Z398 1)⟩,⟨(R u117 Z1058 117),(R (R Z3183 u46 46) u58 58),(R (R (R Z5019 u79 79) u106 106) u126 126),(R u117 Z1058 117)⟩,⟨(R u32 Z1515 32),Z3760,(R (R (R Z5490 u91 91) u112 112) u120 120),(R u32 Z1515 32)⟩,⟨Z2038,(R (R Z4624 u109 109) u112 112),(R (R (R Z7289 u46 46) u64 64) u110 110),Z2038⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z2236 u105 105) u123 123),(R Z4754 u78 78),(R Z7471 u16 16)⟩,⟨(R u68 Z590 68),(R u53 Z2754 53),(R Z4912 u79 79),(R u68 Z590 68)⟩,⟨(R u87 Z1176 87),Z3352,(R (R Z5095 u91 91) u112 112),(R u87 Z1176 87)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z3876,(R (R Z5570 u112 112) u126 126),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩⟩,⟨⟨(R u68 Z160 68),Z2402,(R (R (R Z4793 u78 78) u90 90) u114 114),(R (R (R Z7845 u46 46) u64 64) u110 110)⟩,⟨Z716,(R u117 Z2846 117),(R (R Z4954 u79 79) u91 91),Z716⟩,⟨Z1347,Z3531,(R (R Z5165 u109 109) u112 112),Z1347⟩,⟨(R u53 Z1879 53),(R (R Z4018 u78 78) u109 109),(R (R Z5849 u112 112) u120 120),(R u53 Z1879 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R Z4819 u78 78) u112 112),(R Z275 u78 78)⟩,⟨Z887,(R u124 (R u122 Z3090 122) 124),(R (R Z4977 u79 79) u126 126),Z887⟩,⟨(R (R Z1499 u89 89) u125 125),Z3675,(R Z5354 u90 90),(R (R Z1499 u89 89) u125 125)⟩,⟨Z1998,(R (R Z4116 u79 79) u126 126),(R Z7053 u16 16),Z1998⟩⟩,⟨⟨Z459,Z2678,(R (R Z4874 u78 78) u126 126),Z459⟩,⟨Z1098,(R Z3233 u64 64),(R (R (R Z5029 u79 79) u109 109) u112 112),Z1098⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),Z3823,(R Z5524 u109 109),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,⟨Z2047,(R Z4672 u112 112),(R Z7304 u16 16),Z2047⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z2243,(R (R Z4761 u78 78) u112 112),(R (R (R Z7479 u16 16) u46 46) u110 110)⟩,⟨Z609,(R u53 Z2758 53),(R (R Z4917 u79 79) u120 120),Z609⟩,⟨(R u87 Z1181 87),Z3375,(R Z5101 u91 91),(R u87 Z1181 87)⟩,⟨Z1729,Z3880,(R Z5678 u126 126),Z1729⟩⟩,⟨⟨(R u68 Z164 68),Z2406,(R (R Z4799 u78 78) u91 91),(R u68 Z164 68)⟩,⟨Z720,Z2878,(R (R (R Z4959 u79 79) u91 91) u112 112),Z720⟩,⟨(R u32 Z1395 32),Z3575,(R (R Z5174 u112 112) u120 120),(R u32 Z1395 32)⟩,⟨(R u117 Z1900 117),(R (R Z4042 u78 78) u126 126),(R Z6764 u16 16),(R u117 Z1900 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z2475 u46 46) u64 64),(R (R Z4824 u78 78) u126 126),(R u4 Z346 4)⟩,⟨(R u4 Z973 4),(R u57 (R u53 Z3110 53) 57),(R (R Z4998 u79 79) u120 120),(R u4 Z973 4)⟩,⟨(R u32 Z1503 32),Z3729,(R (R Z5423 u91 91) u109 109),(R u32 Z1503 32)⟩,⟨Z2021,Z4135,(R Z7173 u16 16),Z2021⟩⟩,⟨⟨Z512,(R u53 Z2725 53),(R (R Z4882 u78 78) u109 109),Z512⟩,⟨Z1117,Z3245,(R (R (R Z5040 u79 79) u112 112) u126 126),Z1117⟩,⟨(R u32 Z1554 32),Z3830,(R Z5535 u112 112),(R u32 Z1554 32)⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z4737 u78 78) u79 79),(R Z7414 u16 16),(R (R Z2081 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2140,(R (R (R Z4743 u78 78) u79 79) u109 109),(R (R (R Z7449 u16 16) u46 46) u110 110)⟩,⟨(R u4 Z554 4),(R u117 Z2737 117),(R (R (R Z4892 u78 78) u114 114) u126 126),(R u4 Z554 4)⟩,⟨(R u87 Z1158 87),(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),(R (R Z5053 u79 79) u120 120),(R u87 Z1158 87)⟩,⟨(R u32 Z1563 32),Z3854,(R (R Z5559 u109 109) u112 112),(R u32 Z1563 32)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z2290 u106 106) u112 112),(R (R Z4785 u78 78) u90 90),(R (R Z7783 u46 46) u110 110)⟩,⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R u117 Z2789 117),(R (R Z4940 u79 79) u90 90),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u57 Z1239 57),Z3430,(R Z5109 u114 114),(R u57 Z1239 57)⟩,⟨(R u4 Z1825 4),Z3886,(R (R (R Z5772 u106 106) u112 112) u126 126),(R u4 Z1825 4)⟩⟩,⟨⟨(R u1 Z186 1),Z2414,(R (R (R Z4809 u78 78) u91 91) u120 120),(R u1 Z186 1)⟩,⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R u57 Z2928 57),(R Z4968 u79 79),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1447,Z3609,(R Z5182 u114 114),Z1447⟩,⟨Z1951,(R Z4068 u79 79),(R Z6936 u16 16),Z1951⟩⟩,⟨⟨(R u68 Z366 68),(R Z2581 u58 58),(R (R Z4842 u78 78) u112 112),(R u68 Z366 68)⟩,⟨(R u68 Z1008 68),(R (R Z3180 u58 58) u64 64),(R (R (R Z5013 u79 79) u106 106) u109 109),(R u68 Z1008 68)⟩,⟨(R u32 Z1512 32),Z3756,(R (R (R Z5466 u91 91) u106 106) u112 112),(R u32 Z1512 32)⟩,⟨Z2030,(R Z4524 u109 109),(R Z7199 u16 16),Z2030⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2196,(R (R Z4750 u78 78) u79 79),(R (R (R Z7464 u16 16) u46 46) u110 110)⟩,⟨(R u68 Z583 68),(R u117 Z2745 117),(R Z4907 u79 79),(R u68 Z583 68)⟩,⟨(R u87 Z1169 87),Z3339,(R (R Z5092 u91 91) u106 106),(R u87 Z1169 87)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z3873,(R (R Z5564 u109 109) u126 126),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R Z2320 u46 46),(R (R Z4790 u78 78) u90 90),(R (R Z7833 u46 46) u110 110)⟩,⟨Z658,(R u53 Z2817 53),(R (R (R Z4950 u79 79) u90 90) u126 126),Z658⟩,⟨(R Z1310 u58 58),Z3489,(R Z5142 u114 114),(R Z1310 u58 58)⟩,⟨(R u68 Z1851 68),(R (R Z3976 u78 78) u79 79),(R (R (R Z5833 u109 109) u120 120) u126 126),(R u68 Z1851 68)⟩⟩,⟨⟨(R u65 Z219 65),Z2420,(R (R Z4816 u78 78) u106 106),(R u65 Z219 65)⟩,⟨(R u1 Z814 1),(R u57 Z3012 57),(R (R Z4973 u79 79) u114 114),(R u1 Z814 1)⟩,⟨Z1472,Z3619,(R (R (R Z5325 u90 90) u91 91) u126 126),Z1472⟩,⟨Z1977,(R Z4088 u79 79),(R Z6943 u16 16),Z1977⟩⟩,⟨⟨(R u65 Z415 65),Z2666,(R (R (R Z4860 u78 78) u106 106) u109 109),(R u65 Z415 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R Z5020 u79 79) u106 106),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u32 Z1516 32),Z3762,(R (R (R Z5495 u91 91) u114 114) u120 120),(R u32 Z1516 32)⟩,⟨Z2041,(R Z4648 u109 109),(R Z7297 u16 16),Z2041⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z2239 u105 105) u123 123),(R Z4757 u78 78),(R (R (R Z7475 u16 16) u46 46) u110 110)⟩,⟨Z599,(R u53 Z2755 53),(R (R Z4913 u79 79) u109 109),Z599⟩,⟨(R u87 Z1177 87),Z3353,(R (R Z5096 u91 91) u114 114),(R u87 Z1177 87)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z3877,(R Z5579 u126 126),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩⟩,⟨⟨(R u68 Z161 68),Z2403,(R (R (R Z4795 u78 78) u90 90) u120 120),(R u68 Z161 68)⟩,⟨Z717,(R u117 (R u87 Z2847 87) 117),(R (R Z4955 u79 79) u91 91),Z717⟩,⟨Z1349,Z3566,(R (R Z5166 u109 109) u114 114),Z1349⟩,⟨(R u53 Z1885 53),(R (R Z4020 u78 78) u109 109),(R (R Z5871 u120 120) u126 126),(R u53 Z1885 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R Z4820 u78 78) u114 114),(R Z276 u78 78)⟩,⟨Z932,(R u124 (R u122 Z3091 122) 124),(R Z4991 u79 79),Z932⟩,⟨Z1500,Z3684,(R (R (R Z5374 u90 90) u106 106) u109 109),Z1500⟩,⟨Z2001,(R Z4118 u79 79),(R Z7072 u16 16),Z2001⟩⟩,⟨⟨Z462,(R u53 Z2721 53),(R (R (R Z4876 u78 78) u109 109) u112 112),Z462⟩,⟨Z1100,(R Z3234 u64 64),(R (R (R Z5032 u79 79) u109 109) u120 120),Z1100⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),Z3826,(R Z5525 u112 112),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨Z2050,(R (R Z4733 u78 78) u79 79),(R (R Z7306 u16 16) u64 64),Z2050⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z2249,(R (R Z4762 u78 78) u114 114),(R Z7480 u16 16)⟩,⟨Z612,(R u53 Z2759 53),(R (R Z4919 u79 79) u126 126),Z612⟩,⟨Z1182,Z3385,Z5104,Z1182⟩,⟨Z1787,Z3881,(R (R Z5728 u109 109) u120 120),Z1787⟩⟩,⟨⟨(R u68 Z165 68),Z2408,(R (R Z4802 u78 78) u91 91),(R u68 Z165 68)⟩,⟨Z722,(R Z2880 u64 64),(R (R (R Z4962 u79 79) u91 91) u120 120),Z722⟩,⟨(R u32 Z1399 32),Z3589,(R (R Z5176 u112 112) u126 126),(R u32 Z1399 32)⟩,⟨(R u117 Z1903 117),(R (R Z4044 u78 78) u126 126),(R Z6783 u16 16),(R u117 Z1903 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z4825 u78 78),(R u4 Z347 4)⟩,⟨(R u4 Z986 4),(R u57 (R u53 Z3116 53) 57),(R (R Z5000 u79 79) u126 126),(R u4 Z986 4)⟩,⟨(R u32 Z1504 32),Z3732,(R (R Z5427 u91 91) u120 120),(R u32 Z1504 32)⟩,⟨Z2025,(R Z4405 u120 120),(R Z7189 u16 16),Z2025⟩⟩,⟨⟨Z514,(R u53 Z2728 53),(R (R Z4884 u78 78) u112 112),Z514⟩,⟨Z1123,Z3247,(R (R (R Z5045 u79 79) u114 114) u126 126),Z1123⟩,⟨(R u32 Z1556 32),Z3833,(R Z5538 u120 120),(R u32 Z1556 32)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z4739 u78 78) u79 79),(R (R (R Z7419 u16 16) u46 46) u110 110),(R (R Z2082 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2151,(R (R (R Z4744 u78 78) u79 79) u112 112),(R Z7450 u16 16)⟩,⟨(R u4 Z555 4),(R u117 Z2740 117),(R (R Z4896 u78 78) u126 126),(R u4 Z555 4)⟩,⟨(R u87 Z1161 87),Z3317,(R (R Z5056 u79 79) u126 126),(R u87 Z1161 87)⟩,⟨Z1572,Z3861,(R (R Z5560 u109 109) u114 114),Z1572⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R Z2316 u46 46),(R (R Z4787 u78 78) u90 90),(R (R Z7819 u46 46) u110 110)⟩,⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R u53 Z2807 53),(R (R Z4941 u79 79) u90 90),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u57 Z1242 57),Z3462,(R Z5111 u120 120),(R u57 Z1242 57)⟩,⟨(R u4 Z1828 4),(R (R Z3973 u78 78) u79 79),(R (R Z5792 u109 109) u120 120),(R u4 Z1828 4)⟩⟩,⟨⟨(R u1 Z193 1),Z2415,(R (R (R Z4811 u78 78) u91 91) u126 126),(R u1 Z193 1)⟩,⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R u57 Z2929 57) u58 58),(R Z4970 u79 79),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1469,Z3613,(R (R Z5315 u90 90) u91 91),Z1469⟩,⟨Z1962,(R Z4076 u79 79),(R Z6937 u16 16),Z1962⟩⟩,⟨⟨(R u68 Z367 68),Z2636,(R (R Z4852 u78 78) u112 112),(R u68 Z367 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z5014 u79 79) u106 106) u112 112),(R u53 Z1032 53)⟩,⟨(R u32 Z1513 32),Z3758,(R (R (R Z5469 u91 91) u106 106) u120 120),(R u32 Z1513 32)⟩,⟨Z2032,Z4552,(R (R Z7201 u16 16) u64 64),Z2032⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2198,(R (R Z4752 u78 78) u90 90),(R Z7468 u16 16)⟩,⟨(R u68 Z586 68),(R u117 Z2751 117),(R Z4910 u79 79),(R u68 Z586 68)⟩,⟨(R u87 Z1172 87),Z3341,(R Z5093 u91 91),(R u87 Z1172 87)⟩,⟨(R u32 Z1611 32),Z3874,(R Z5567 u112 112),(R u32 Z1611 32)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z2321,(R (R (R Z4791 u78 78) u90 90) u109 109),(R (R Z7837 u46 46) u110 110)⟩,⟨Z660,(R u53 Z2820 53),(R (R Z4951 u79 79) u90 90),Z660⟩,⟨(R Z1311 u58 58),Z3498,(R (R Z5151 u106 106) u114 114),(R Z1311 u58 58)⟩,⟨(R u68 Z1863 68),(R (R Z3988 u78 78) u90 90),(R (R Z5834 u109 109) u120 120),(R u68 Z1863 68)⟩⟩,⟨⟨Z228,Z2421,(R Z4817 u78 78),Z228⟩,⟨Z864,(R u57 Z3014 57),(R Z4974 u79 79),Z864⟩,⟨Z1476,Z3620,(R (R Z5332 u90 90) u109 109),Z1476⟩,⟨Z1984,(R (R Z4092 u79 79) u109 109),(R (R Z6945 u16 16) u64 64),Z1984⟩⟩,⟨⟨(R u65 Z418 65),Z2667,(R (R Z4869 u78 78) u112 112),(R u65 Z418 65)⟩,⟨(R u117 Z1067 117),Z3211,(R (R Z5025 u79 79) u120 120),(R u117 Z1067 117)⟩,⟨Z1518,Z3776,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1518⟩,⟨Z2044,(R Z4656 u112 112),(R Z7298 u16 16),Z2044⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z2240 u123 123),(R (R Z4758 u78 78) u106 106),(R Z7476 u16 16)⟩,⟨Z602,(R u53 Z2756 53),(R (R Z4915 u79 79) u114 114),Z602⟩,⟨(R u87 Z1179 87),Z3355,(R (R Z5098 u91 91) u120 120),(R u87 Z1179 87)⟩,⟨(R u1 Z1663 1),Z3878,(R (R Z5582 u120 120) u126 126),(R u1 Z1663 1)⟩⟩,⟨⟨(R u68 Z162 68),Z2404,(R (R (R Z4797 u78 78) u90 90) u126 126),(R u68 Z162 68)⟩,⟨Z718,(R u117 (R u87 Z2848 87) 117),(R (R Z4957 u79 79) u91 91),Z718⟩,⟨Z1364,Z3570,(R (R Z5168 u109 109) u120 120),Z1364⟩,⟨(R u53 Z1888 53),(R (R Z4022 u78 78) u112 112),(R (R (R Z6697 u46 46) u64 64) u110 110),(R u53 Z1888 53)⟩⟩,⟨⟨(R Z302 u23 23),(R (R (R Z2451 u79 79) u109 109) u112 112),(R Z4821 u78 78),(R Z302 u23 23)⟩,⟨(R Z938 u23 23),(R u124 (R u122 Z3092 122) 124),(R Z4993 u79 79),(R Z938 u23 23)⟩,⟨(R u32 Z1501 32),Z3710,(R (R (R Z5375 u90 90) u106 106) u112 112),(R u32 Z1501 32)⟩,⟨Z2010,(R Z4120 u79 79),(R Z7073 u16 16),Z2010⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R u53 Z2722 53),(R (R (R Z4879 u78 78) u109 109) u120 120),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1104,(R Z3235 u64 64),(R (R (R Z5034 u79 79) u109 109) u126 126),Z1104⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),Z3827,(R Z5528 u120 120),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R (R Z4735 u78 78) u79 79) u90 90),(R (R Z7384 u46 46) u110 110),(R (R Z2077 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z2255,(R (R Z4764 u78 78) u120 120),(R (R (R Z7483 u16 16) u46 46) u110 110)⟩,⟨Z615,(R u53 Z2760 53),(R Z4920 u79 79),Z615⟩,⟨(R u32 Z1197 32),Z3417,(R Z5105 u106 106),(R u32 Z1197 32)⟩,⟨Z1802,Z3882,(R (R Z5734 u112 112) u120 120),Z1802⟩⟩,⟨⟨(R u68 Z168 68),Z2410,(R (R Z4804 u78 78) u91 91),(R u68 Z168 68)⟩,⟨Z723,(R Z2881 u64 64),(R (R (R Z4964 u79 79) u91 91) u126 126),Z723⟩,⟨(R u32 Z1400 32),Z3591,(R Z5177 u112 112),(R u32 Z1400 32)⟩,⟨(R u117 Z1907 117),(R Z4048 u78 78),(R (R (R Z6789 u16 16) u46 46) u110 110),(R u117 Z1907 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z4838 u78 78),(R u4 Z353 4)⟩,⟨(R u4 Z989 4),(R u57 (R u53 Z3122 53) 57),(R (R Z5002 u79 79) u106 106),(R u4 Z989 4)⟩,⟨Z1509,Z3733,(R (R Z5429 u91 91) u126 126),Z1509⟩,⟨Z2026,(R Z4407 u120 120),(R Z7192 u16 16),Z2026⟩⟩,⟨⟨Z515,(R u53 Z2731 53),(R (R (R Z4885 u78 78) u112 112) u120 120),Z515⟩,⟨Z1124,(R (R Z3258 u123 123) u125 125),(R (R Z5047 u79 79) u120 120),Z1124⟩,⟨(R u32 Z1557 32),Z3835,(R Z5546 u106 106),(R u32 Z1557 32)⟩,⟨(R u57 Z2086 57),(R (R Z4740 u78 78) u79 79),(R (R (R Z7430 u16 16) u46 46) u110 110),(R u57 Z2086 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10709 ok10709)
