import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s32263 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3408255) (lf 548871) (lf 548871)) (node (lf 15637815465) (lf 7516979228) (lf 15637815465) (lf 15637815465)) (node (lf 14027415693) (lf 1035941170838765646) (lf 14027415693) (lf 14027415693)) (node (lf 2007219) (lf 140752253452300) (lf 2007219) (lf 2007219))) (node (node (lf 1812045835) (lf 837768495663366196) (lf 1812045835) (lf 1812045835)) (node (lf 11879702673) (lf 10603987034) (lf 11879702673) (lf 11879702673)) (node (lf 134704738771141) (lf 1144031961552912470) (lf 134704738771141) (lf 134704738771141)) (node (lf 14020088513050675347516) (lf 1153012774138593302) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 46732801187861) (lf 1135024762768031830) (lf 46732801187861) (lf 46732801187861)) (node (lf 32439015923739) (lf 1035923579323858990) (lf 32439015923739) (lf 32439015923739)) (node (lf 17047404702) (lf 1022401787338113038) (lf 17047404702) (lf 17047404702)) (node (lf 3227927) (lf 1044938478381236284) (lf 3227927) (lf 3227927))) (node (node (lf 12819112095) (lf 1026916379263352860) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 7822347331036307374138) (lf 4765294659) (lf 4765294659)) (node (lf 128108407095464) (lf 846777891659677752) (lf 128108407095464) (lf 128108407095464)) (node (lf 3178841) (lf 7674701319752812838968) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597579) (lf 117656804573212) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 139646433427484) (lf 12550758539) (lf 12550758539)) (node (lf 12322920481182758551566) (lf 963886874932985940) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8121131061) (lf 990888684574605326) (lf 8121131061) (lf 8121131061))) (node (node (lf 1155211) (lf 1135006071070359604) (lf 1155211) (lf 1155211)) (node (lf 31339638464533) (lf 126454441377894) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788998) (lf 139646433362010) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17249067255) (lf 972865490777735194) (lf 17249067255) (lf 17249067255))) (node (node (lf 963853893275631750) (lf 138547391594592) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227823600260169882) (lf 9371783757939645825076) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731139018789) (lf 846758100450377748) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244337) (lf 1044953871544025176) (lf 3244337) (lf 3244337))) (node (node (lf 1335331) (lf 1135006070465789980) (lf 1335331) (lf 1335331)) (node (lf 14295834821) (lf 963872580879171642) (lf 14295834821) (lf 14295834821)) (node (lf 1859787) (lf 972880880249536572) (lf 1859787) (lf 1859787)) (node (lf 3490145) (lf 1153025970828460092) (lf 3490145) (lf 3490145)))) (node (node (node (lf 581639) (lf 98966650789940) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 98966650617908) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 1135023662652194900) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 828750302298963988) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957263) (lf 1144016568860000314) (lf 5435957263) (lf 5435957263)) (node (lf 103915996881045) (lf 7600896323561772761134) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 138546787582048) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 8560181047596826542106) (lf 3195139) (lf 3195139))) (node (node (lf 12416458905) (lf 8053981191) (lf 12416458905) (lf 12416458905)) (node (lf 138551150198964) (lf 963869282344288308) (lf 138551150198964) (lf 138551150198964)) (node (lf 108203214782563297027211302) (lf 124806919094328) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522875) (lf 990893084231794726) (lf 3522875) (lf 3522875))) (node (node (lf 15369314469) (lf 113256140750876) (lf 15369314469) (lf 15369314469)) (node (lf 8486466157489704943750) (lf 1135009369001033786) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523735119) (lf 127558584336488) (lf 8523735119) (lf 8523735119)) (node (lf 3457387) (lf 140752253861950) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1187975) (lf 10604306544) (lf 1187975) (lf 1187975)) (node (lf 131404458762415) (lf 113260301844558) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 117655261102166) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543863466164280) (lf 1153024868632461332) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1543675923) (lf 116557158809684) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 9371900848231422787630) (lf 1515577) (lf 1515577)) (node (lf 977398781112287384) (lf 1144040757646000230) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3244301) (lf 846773497706807344) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 117658348077084) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015844126878) (lf 98964100350004) (lf 105015844126878) (lf 105015844126878)) (node (lf 66528037642343) (lf 1044959919126413348) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260743) (lf 990895283926171696) (lf 3260743) (lf 3260743))) (node (node (lf 3825541159) (lf 117653784674332) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 7896161339924160348238) (lf 14027399365) (lf 14027399365)) (node (lf 13577312605488242360368) (lf 972865489838211084) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3424633)))) (node (node (node (node (lf 548899) (lf 3539327) (lf 548899) (lf 548899)) (node (lf 3959808043) (lf 1035953265466703900) (lf 3959808043) (lf 3959808043)) (node (lf 14832771269) (lf 1144027563506270286) (lf 14832771269) (lf 14832771269)) (node (lf 2023603) (lf 7305586271203111387150) (lf 2023603) (lf 2023603))) (node (node (lf 11476770955) (lf 954862085975212084) (lf 11476770955) (lf 11476770955)) (node (lf 3959857203) (lf 138549069316186) (lf 3959857203) (lf 3959857203)) (node (lf 121510330671253) (lf 125351037239386) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664395965) (lf 1153022669743390742) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 99516071190675) (lf 8926265434) (lf 99516071190675) (lf 99516071190675)) (node (lf 94905178115550791936065562) (lf 1135002771931463726) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 23623114832) (lf 1022418280012775438) (lf 23623114832) (lf 23623114832)) (node (lf 3375389) (lf 120959031050302) (lf 3375389) (lf 3375389))) (node (node (lf 10671579279) (lf 1135002771930857500) (lf 10671579279) (lf 10671579279)) (node (lf 13624729795) (lf 8486430117691059191866) (lf 13624729795) (lf 13624729795)) (node (lf 892971) (lf 1022425979412856888) (lf 892971) (lf 892971)) (node (lf 3342681) (lf 1153025970560024632) (lf 3342681) (lf 3342681)))) (node (node (node (lf 7158066364012550996100) (lf 9060483100) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12684976293) (lf 927837191353778222) (lf 12684976293) (lf 12684976293)) (node (lf 14027448519) (lf 9371909876321398472788) (lf 14027448519) (lf 14027448519)) (node (lf 7852564565) (lf 1153024868229808142) (lf 7852564565) (lf 7852564565))) (node (node (lf 9961593089371192508422) (lf 954865384510095418) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103916265447603) (lf 139648580960368) (lf 103916265447603) (lf 103916265447603)) (node (lf 16577667287) (lf 1035953265466703968) (lf 16577667287) (lf 16577667287)) (node (lf 17249067199) (lf 990888685379911706) (lf 17249067199) (lf 17249067199))) (node (node (lf 3825410071) (lf 125352379449351) (lf 3825410071) (lf 3825410071)) (node (lf 8389107771) (lf 927840486801653812) (lf 8389107771) (lf 8389107771)) (node (lf 134705812644005) (lf 140752723279892) (lf 134705812644005) (lf 134705812644005)) (node (lf 3424565) (lf 140753058922600) (lf 3424565) (lf 3424565))) (node (node (lf 11476983971) (lf 963872580610506780) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 963872582892437562) (lf 56630687948871) (lf 56630687948871)) (node (lf 1126030763894587562) (lf 1044959920737026108) (lf 1126030763894587562) (lf 1126030763894587562)) (node (lf 3457381) (lf 1153035866433257532) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1630343) (lf 113260301951054) (lf 1630343) (lf 1630343)) (node (lf 34637904994319) (lf 927843788423544890) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396716465226540187664) (lf 9298185950421209350228) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1040503) (lf 120957017686036) (lf 1040503) (lf 1040503))) (node (node (lf 9731956877) (lf 963883579015348302) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759956) (lf 837765196256067630) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348761) (lf 1035953266674679908) (lf 53332287348761) (lf 53332287348761)) (node (lf 3416479) (lf 1153040262198132762) (lf 3416479) (lf 3416479))) (node (node (lf 1269787) (lf 139646903238768) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 963869284357554228) (lf 8523341883) (lf 8523341883)) (node (lf 135805324288167) (lf 124807724400708) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440961) (lf 990896382766727206) (lf 3440961) (lf 3440961))) (node (node (lf 1368103) (lf 113257751363612) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 1026922977675739194) (lf 5973286983) (lf 5973286983)) (node (lf 16040911055) (lf 140754334580840) (lf 16040911055) (lf 16040911055)) (node (lf 3441009) (lf 1153040265150922822) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1187973) (lf 138549069406332) (lf 1187973) (lf 1187973)) (node (lf 7010555477762724118670) (lf 116558836482132) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 46734814781461) (lf 1026938369496318038) (lf 46734814781461) (lf 46734814781461)) (node (lf 1024123) (lf 990900779605344276) (lf 1024123) (lf 1024123))) (node (node (lf 10403094675) (lf 1035944471454072916) (lf 10403094675) (lf 10403094675)) (node (lf 466985) (lf 9371909855430677545006) (lf 466985) (lf 466985)) (node (lf 1558312547387064346) (lf 1144052852273938544) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3211535) (lf 140749300826160) (lf 3211535) (lf 3211535))) (node (node (lf 1279055281468424212) (lf 126454441230364) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 139650795946142) (lf 1026919678603984948) (lf 139650795946142) (lf 139650795946142)) (node (lf 66528037642341) (lf 1022418281623388198) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440975) (lf 1153025970023153712) (lf 3440975) (lf 3440975))) (node (node (lf 7046766629) (lf 117655261069340) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 954876378753957966) (lf 15638077641) (lf 15638077641)) (node (lf 958547) (lf 990888684440387596) (lf 958547) (lf 958547)) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 95666437472284) (lf 1335429) (lf 1335429)) (node (lf 1433771) (lf 1144039658134208540) (lf 1433771) (lf 1433771)) (node (lf 120960239354052) (lf 1035941172046774350) (lf 120960239354052) (lf 120960239354052)) (node (lf 1859795) (lf 792721504877281294) (lf 1859795) (lf 1859795))) (node (node (lf 13624270987) (lf 98965106933812) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 138549069316192) (lf 12148170899) (lf 12148170899)) (node (lf 8117540287063797563540) (lf 138546787385434) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153060609606779068) (lf 1153030366324899862) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 954846693886673028) (lf 9060614234) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399648923) (lf 7822257255745224917044) (lf 103916399648923) (lf 103916399648923)) (node (lf 843875) (lf 1022431474152505358) (lf 843875) (lf 843875)) (node (lf 3195173) (lf 936857584882286662) (lf 3195173) (lf 3195173))) (node (node (lf 12819095695) (lf 954862082686615580) (lf 12819095695) (lf 12819095695)) (node (lf 1613893) (lf 954865381624414266) (lf 1613893) (lf 1613893)) (node (lf 811083) (lf 124809335210040) (lf 811083) (lf 811083)) (node (lf 3473755) (lf 1153030368606601272) (lf 3473755) (lf 3473755)))) (node (node (node (lf 565253) (lf 9060614172) (lf 565253) (lf 565253)) (node (lf 11879620749) (lf 95668115800110) (lf 11879620749) (lf 11879620749)) (node (lf 14027448463) (lf 116555749474388) (lf 14027448463) (lf 14027448463)) (node (lf 16980549845) (lf 1153030365788028942) (lf 16980549845) (lf 16980549845))) (node (node (lf 6420178585566483398790) (lf 1026922978548154426) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915996995733) (lf 6862999539014284247086) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415255) (lf 1144039658134208608) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445881521099734106302) (lf 990893083426488346) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5973155865) (lf 126451354222597) (lf 5973155865) (lf 5973155865)) (node (lf 4094074909) (lf 7896161325630509187124) (lf 4094074909) (lf 4094074909)) (node (lf 1099005867797004452) (lf 1044959918186889238) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3424567) (lf 1153022670682914852) (lf 3424567) (lf 3424567))) (node (node (lf 10773132748219717271556) (lf 1035930175722176540) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 127008023060679) (lf 1026922976333479994) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 140754334285892) (lf 1957999) (lf 1957999)) (node (lf 3424615) (lf 140752253845564) (lf 3424615) (lf 3424615)))) (node (node (node (lf 204805) (lf 117658348478550) (lf 204805) (lf 204805)) (node (lf 91277957943850287122137102) (lf 1026922980225876026) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5839167571) (lf 9371981933915436531796) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 1153018271562596372) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805715085) (lf 113258624057422) (lf 10805715085) (lf 10805715085)) (node (lf 3825623063) (lf 927837187193028654) (lf 3825623063) (lf 3825623063)) (node (lf 103972048106303450790821912) (lf 1135032458745348196) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3178761) (lf 846766900637040676) (lf 3178761) (lf 3178761))) (node (node (lf 102815008776339) (lf 139646903238776) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341807) (lf 1026919677798596660) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266394310) (lf 15235514528) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195205) (lf 1153049059096592422) (lf 3195205) (lf 3195205))) (node (node (lf 783718705347707014) (lf 116554273030172) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028805) (lf 9298194943326812946490) (lf 7047028805) (lf 7047028805)) (node (lf 16040714415) (lf 720657313635139596) (lf 16040714415) (lf 16040714415)) (node (lf 3391859) (lf 1153040265822011472) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1253521) (lf 837765197128482862) (lf 1253521) (lf 1253521)) (node (lf 8781505959783715618958) (lf 116558836727892) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308434414017740820) (lf 1135024762163822678) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2072827) (lf 1153049057888632852) (lf 2072827) (lf 2072827))) (node (node (lf 12013723795) (lf 1135023663256404052) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 1135002771931217966) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980353237) (lf 1022395190134030348) (lf 16980353237) (lf 16980353237)) (node (lf 3178773) (lf 972878685319921720) (lf 3178773) (lf 3178773))) (node (node (lf 88521357615247) (lf 139648580960284) (lf 88521357615247) (lf 88521357615247)) (node (lf 4094107697) (lf 9298194940028278063156) (lf 4094107697) (lf 4094107697)) (node (lf 66528037642281) (lf 140752723427366) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391829) (lf 1153035865627951152) (lf 3391829) (lf 3391829))) (node (node (lf 11342766245) (lf 6443188252) (lf 11342766245) (lf 11342766245)) (node (lf 6107521091) (lf 8486466157483194499150) (lf 6107521091) (lf 6107521091)) (node (lf 974899) (lf 1153022669072302092) (lf 974899) (lf 974899)) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 102263507337244) (lf 1335431) (lf 1335431)) (node (lf 11745452195) (lf 8053981212) (lf 11745452195) (lf 11745452195)) (node (lf 120960239304844) (lf 1135020364117508174) (lf 120960239304844) (lf 120960239304844)) (node (lf 2007157) (lf 1153011674090078222) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 98964972896308) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 125354929750116) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 1135032458745249882) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093884496544902529086) (lf 792721505682587674) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10256777027746147745798) (lf 125353251864672) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224227824150620029098) (lf 8486340042399976734772) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892579) (lf 140754333843470) (lf 1892579) (lf 1892579)) (node (lf 3326245) (lf 120960239009872) (lf 3326245) (lf 3326245))) (node (node (lf 10805821592) (lf 1026919677798285340) (lf 10805821592) (lf 10805821592)) (node (lf 11953940565910847266820) (lf 954865383100809274) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 109412288176133264657432618) (lf 855787289937690684) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3375457) (lf 1153040264211398712) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1613957) (lf 138547525812252) (lf 1613957) (lf 1613957)) (node (lf 96768433094796) (lf 98966650437684) (lf 96768433094796) (lf 96768433094796)) (node (lf 13893165199) (lf 1026937269984690260) (lf 13893165199) (lf 13893165199)) (node (lf 16443416757) (lf 720658413683654676) (lf 16443416757) (lf 16443416757))) (node (node (lf 7600842271574514024582) (lf 102263507845178) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 134702859493557) (lf 810743596881182766) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430036119) (lf 1144040757645852768) (lf 14430036119) (lf 14430036119)) (node (lf 17249059068) (lf 1153024869035114522) (lf 17249059068) (lf 17249059068))) (node (node (lf 14563877015) (lf 126452763656294) (lf 14563877015) (lf 14563877015)) (node (lf 12685107381) (lf 8486457135990288580660) (lf 12685107381) (lf 12685107381)) (node (lf 1892455) (lf 140754333941786) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 6936768496512700645414) (lf 3391803) (lf 3391803))) (node (node (lf 10773348927599102173188) (lf 1144016568389681180) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 7896134315035445444742) (lf 1026922976333529146) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584210991) (lf 124809335472216) (lf 7584210991) (lf 7584210991)) (node (lf 3309929) (lf 7969930293024530235454) (lf 3309929) (lf 3309929)))) (node (node (node (lf 335897) (lf 10604306528) (lf 335897) (lf 335897)) (node (lf 105015240155303) (lf 1135009371282964538) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430150867) (lf 1135023662652391508) (lf 14430150867) (lf 14430150867)) (node (lf 66528440295513) (lf 8560117993903508357140) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14027071633) (lf 1135020364721520718) (lf 14027071633) (lf 14027071633)) (node (lf 3422871575) (lf 954858784957300782) (lf 3422871575) (lf 3422871575)) (node (lf 119311441764505) (lf 126451891175526) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293449) (lf 972868789715271718) (lf 3293449) (lf 3293449))) (node (node (lf 102265185853586) (lf 98966650126364) (lf 102265185853586) (lf 102265185853586)) (node (lf 105015911243935) (lf 1144013269855060020) (lf 105015911243935) (lf 105015911243935)) (node (lf 1908841) (lf 1022418281489170468) (lf 1908841) (lf 1908841)) (node (lf 3342661) (lf 7231970450385677025328) (lf 3342661) (lf 3342661))) (node (node (lf 1035923583015338118) (lf 116555749425180) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 1144016568390123578) (lf 13490512069) (lf 13490512069)) (node (lf 62129454063665) (lf 792721504743063564) (lf 62129454063665) (lf 62129454063665)) (node (lf 3539315) (lf 140753059414120) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1646745) (lf 1026916381478387758) (lf 1646745) (lf 1646745)) (node (lf 7583703087) (lf 1035945572643422294) (lf 7583703087) (lf 7583703087)) (node (lf 121510330785941) (lf 1035945570093285462) (lf 121510330785941) (lf 121510330785941)) (node (lf 1711436586065756268) (lf 120957017702422) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7748434236364146507923) (lf 1026938371710943318) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716906541208) (lf 95665565466670) (lf 101716906541208) (lf 101716906541208)) (node (lf 17114521759) (lf 124809334849548) (lf 17114521759) (lf 17114521759)) (node (lf 3293461) (lf 855787294031331388) (lf 3293461) (lf 3293461))) (node (node (lf 105014166282391) (lf 954858784151683100) (lf 105014166282391) (lf 105014166282391)) (node (lf 175926021685296) (lf 1144013269855240244) (lf 175926021685296) (lf 175926021685296)) (node (lf 128108541542568) (lf 1130506872374657072) (lf 128108541542568) (lf 128108541542568)) (node (lf 3539285) (lf 1153049059767681072) (lf 3539285) (lf 3539285))) (node (node (lf 11879653541) (lf 8053800988) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 1026933971449757774) (lf 13893198019) (lf 13893198019)) (node (lf 2023669) (lf 1153025967607234572) (lf 2023669) (lf 2023669)) (lf 3506557))))) (node (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 15637881001) (lf 8053850140) (lf 15637881001) (lf 15637881001)) (node (lf 14832722117) (lf 113257214640206) (lf 14832722117) (lf 14832722117)) (node (lf 2056439) (lf 1153049057351761932) (lf 2056439) (lf 2056439))) (node (node (lf 1812062219) (lf 837768495797583924) (lf 1812062219) (lf 1812062219)) (node (lf 97318457376912) (lf 125354929586266) (lf 97318457376912) (lf 97318457376912)) (node (lf 119311307415701) (lf 1135024762164019286) (lf 119311307415701) (lf 119311307415701)) (node (lf 141304224719069) (lf 6936768487716607623190) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 83417800140907063963435012) (lf 1135024762902249558) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665770) (lf 95665565597742) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17047339166) (lf 124805308334094) (lf 17047339166) (lf 17047339166)) (node (lf 3277079) (lf 140750106132540) (lf 3277079) (lf 3277079))) (node (node (lf 105014032031895) (lf 1035923578652311580) (lf 105014032031895) (lf 105014032031895)) (node (lf 5033730115) (lf 7896134307331279798330) (lf 5033730115) (lf 5033730115)) (node (lf 909421) (lf 1022420481854636088) (lf 909421) (lf 909421)) (node (lf 3211609) (lf 7969849224932702535736) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1335443) (lf 8926216220) (lf 1335443) (lf 1335443)) (node (lf 11879669925) (lf 1144052852273938460) (lf 11879669925) (lf 11879669925)) (node (lf 12322920480632667160590) (lf 8412679184486756958292) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389566565) (lf 1153018271159943182) (lf 8389566565) (lf 8389566565))) (node (node (lf 1187981) (lf 1135006070465789959) (lf 1187981) (lf 1187981)) (node (lf 33538661720085) (lf 1135033560538775654) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419557713788950) (lf 138546787582042) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141304358953151) (lf 120957017735194) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 963857191877664902) (lf 1035953267547095140) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1548349) (lf 7822347327737772490804) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280644) (lf 1022420479438716948) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 140751985180760) (lf 3309873) (lf 3309873))) (node (node (lf 2617548835) (lf 1144013269854748700) (lf 2617548835) (lf 2617548835)) (node (lf 15369674949) (lf 963872581281824826) (lf 15369674949) (lf 15369674949)) (node (lf 1859755) (lf 1022435875286089788) (lf 1859755) (lf 1859755)) (node (lf 3514795) (lf 1153029269363392572) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1171591) (lf 98966650806324) (lf 1171591) (lf 1171591)) (node (lf 26941189349391) (lf 98966650683444) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192777) (lf 1144030862041153620) (lf 62128917192777) (lf 62128917192777)) (node (lf 991351) (lf 846764700808478740) (lf 991351) (lf 991351))) (node (node (lf 3288473613) (lf 1144016568994218042) (lf 3288473613) (lf 3288473613)) (node (lf 134702322458773) (lf 7822257252446690033710) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348821) (lf 139646433427552) (lf 53332287348821) (lf 53332287348821)) (node (lf 3252619) (lf 990906277566218266) (lf 3252619) (lf 3252619))) (node (node (lf 14563942553) (lf 9060679792) (lf 14563942553) (lf 14563942553)) (node (lf 1564735) (lf 963869282746941492) (lf 1564735) (lf 1564735)) (node (lf 131407277777095) (lf 103364831240252) (lf 131407277777095) (lf 131407277777095)) (node (lf 3350935) (lf 1153022670817132582) (lf 3350935) (lf 3350935))) (node (node (lf 125906229469349) (lf 1026933971449659420) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 1144016568389992506) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 17181728988) (lf 8523735087) (lf 8523735087)) (node (lf 3285391) (lf 1153049060707205182) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1253511) (lf 10604290168) (lf 1253511) (lf 1253511)) (node (lf 131403519221903) (lf 1135020366399242318) (lf 131403519221903) (lf 131403519221903)) (node (lf 963886882651390098) (lf 117655797973078) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 13872496543863466033208) (lf 7674701299961603538964) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1812111379) (lf 116557293027412) (lf 1812111379) (lf 1812111379)) (node (lf 466997) (lf 963865984212058158) (lf 466997) (lf 466997)) (node (lf 119311374549144) (lf 9372081023002843512934) (lf 119311374549144) (lf 119311374549144)) (node (lf 3260685) (lf 855780696961564720) (lf 3260685) (lf 3260685))) (node (node (lf 33537051025429) (lf 10603937820) (lf 33537051025429) (lf 33537051025429)) (node (lf 139650796044462) (lf 1135006070466150452) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454243913) (lf 140752723410980) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293511) (lf 8560136023695180660784) (lf 3293511) (lf 3293511))) (node (node (lf 7046766631) (lf 117654187327516) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 954876376740692046) (lf 14564270277) (lf 14564270277)) (node (lf 13577312604388730732592) (lf 120957017620492) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8926461959) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468875) (lf 125351842578460) (lf 3154468875) (lf 3154468875)) (node (lf 14027366541) (lf 8486529207877977800782) (lf 14027366541) (lf 14027366541)) (node (lf 2056419) (lf 1153003977508569102) (lf 2056419) (lf 2056419))) (node (node (lf 13624254603) (lf 963869282075574277) (lf 13624254603) (lf 13624254603)) (node (lf 483379) (lf 126454441230432) (lf 483379) (lf 483379)) (node (lf 134705007206549) (lf 126450683084890) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153060609606975708) (lf 1153024868766679062) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 117110136283283) (lf 6443188231) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124557991190806554) (lf 1144009971320422446) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 193520556769360) (lf 846754801915494414) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490077) (lf 1044939577892864062) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 1144009971319816220) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 927843785336537146) (lf 14161600707) (lf 14161600707)) (node (lf 909411) (lf 1022431476971077688) (lf 909411) (lf 909411)) (node (lf 3359067) (lf 990899682509619256) (lf 3359067) (lf 3359067)))) (node (node (node (lf 106501) (lf 125353386082332) (lf 106501) (lf 106501)) (node (lf 11476967565) (lf 954858789118050350) (lf 11476967565) (lf 11476967565)) (node (lf 131405666967751) (lf 116554675732564) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852564533) (lf 990896381156114446) (lf 7852564533) (lf 7852564533))) (node (node (lf 9961593105863934074886) (lf 954865384644313146) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 101716973740197) (lf 138549069316216) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384919) (lf 125351842578528) (lf 14564384919) (lf 14564384919)) (node (lf 17114783983) (lf 1153018271965249562) (lf 17114783983) (lf 17114783983))) (node (node (lf 5972893719) (lf 1135032459349426276) (lf 5972893719) (lf 5972893719)) (node (lf 33539064504349) (lf 927840487338524724) (lf 33539064504349) (lf 33539064504349)) (node (lf 128108474179749) (lf 124805308399638) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522869) (lf 6936768495413189017636) (lf 3522869) (lf 3522869))) (node (node (lf 12013854883) (lf 102260621656092) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 9298122885732774887482) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194661) (lf 140754334220348) (lf 7584194661) (lf 7584194661)) (node (lf 3506533) (lf 990910677894496316) (lf 3506533) (lf 3506533)))) (node (node (node (lf 204807) (lf 113260301967438) (lf 204807) (lf 204807)) (node (lf 34637770711055) (lf 954865386187817018) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448465) (lf 9371972926716181774420) (lf 14027448465) (lf 14027448465)) (node (lf 7986798679) (lf 140748226986004) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715087) (lf 113258623877198) (lf 10805715087) (lf 10805715087)) (node (lf 9002839869819446395028) (lf 9297996778346138517550) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769429) (lf 9298194966416557129828) (lf 66526963769429) (lf 66526963769429)) (node (lf 3514795) (lf 140752253567002) (lf 3514795) (lf 3514795))) (node (node (lf 32437539397651) (lf 139647037456496) (lf 32437539397651) (lf 32437539397651)) (node (lf 516143) (lf 9298122882434240004148) (lf 516143) (lf 516143)) (node (lf 128108608413863) (lf 124807858618438) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522881) (lf 1153025969352065062) (lf 3522881) (lf 3522881))) (node (node (lf 6912598055) (lf 1135020364117164060) (lf 6912598055) (lf 6912598055)) (node (lf 7047028807) (lf 9298185936127558189114) (lf 7047028807) (lf 7047028807)) (node (lf 16040911023) (lf 720654015100207116) (lf 16040911023) (lf 16040911023)) (node (lf 3457393) (lf 140752253927494) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1253509) (lf 139648581017726) (lf 1253509) (lf 1253509)) (node (lf 8781505959783715651750) (lf 116558836531284) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 1035945568885276758) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040507) (lf 990906277163565076) (lf 1040507) (lf 1040507))) (node (node (lf 12013707411) (lf 116557158940756) (lf 12013707411) (lf 12013707411)) (node (lf 991289) (lf 95663954804782) (lf 991289) (lf 991289)) (node (lf 1558312547386998810) (lf 1144052852273938552) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3244303) (lf 846777895753318456) (lf 3244303) (lf 3244303))) (node (node (lf 1279055281468424204) (lf 10604118044) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4228358201) (lf 1026919679140855860) (lf 4228358201) (lf 4228358201)) (node (lf 62129454227529) (lf 846767996055027750) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457359) (lf 7969876242132420296752) (lf 3457359) (lf 3457359))) (node (node (lf 3825606697) (lf 117655797940252) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 9371900865823608832078) (lf 15638143177) (lf 15638143177)) (node (lf 958515) (lf 1153018271025725452) (lf 958515) (lf 958515)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 95666571690012) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 126451354222620) (lf 1400995) (lf 1400995)) (node (lf 114362766885004) (lf 113257751642190) (lf 114362766885004) (lf 114362766885004)) (node (lf 1859763) (lf 828750301896310798) (lf 1859763) (lf 1859763))) (node (node (lf 11476885643) (lf 98965106982964) (lf 11476885643) (lf 11476885643)) (node (lf 12550824099) (lf 139648580960352) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406036) (lf 139646433230938) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1139548161054572732) (lf 1153035863883120662) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 954862087049461892) (lf 8926462042) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916399583387) (lf 7896044232040197341236) (lf 103916399583387) (lf 103916399583387)) (node (lf 811075) (lf 124809334865934) (lf 811075) (lf 811075)) (node (lf 3227941) (lf 972886381901316166) (lf 3227941) (lf 3227941))) (node (node (lf 7010483411371519295630) (lf 963869282075574300) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11953868501719538221060) (lf 954865382027067450) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 811051) (lf 1044959920468590648) (lf 811051) (lf 811051)) (node (lf 3490139) (lf 990906279579484216) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1155205) (lf 8926461980) (lf 1155205) (lf 1155205)) (node (lf 12685025421) (lf 1135002774213197870) (lf 12685025421) (lf 12685025421)) (node (lf 13893198023) (lf 116556286345300) (lf 13893198023) (lf 13893198023)) (node (lf 16980549813) (lf 1153040261392826382) (lf 16980549813) (lf 16980549813))) (node (node (lf 7600770206283894702214) (lf 1026922978682372154) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 99517816152213) (lf 7822230230848925761582) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134471) (lf 126451354222688) (lf 14430134471) (lf 14430134471)) (node (lf 17249059068) (lf 1153022670011826202) (lf 17249059068) (lf 17249059068))) (node (node (lf 10268893333) (lf 126452763590758) (lf 10268893333) (lf 10268893333)) (node (lf 8389107765) (lf 954862083089530932) (lf 8389107765) (lf 8389107765)) (node (lf 1044961022799544484) (lf 140752723296278) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3473719) (lf 1153024869706203172) (lf 3473719) (lf 3473719))) (node (node (lf 10773348921001831055364) (lf 102262098051100) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127007486173379) (lf 1035930175722438714) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584211047) (lf 1044959921408114758) (lf 7584211047) (lf 7584211047)) (node (lf 3457383) (lf 1153049060572987452) (lf 3457383) (lf 3457383)))) (node (node (node (lf 204817) (lf 10604290138) (lf 204817) (lf 204817)) (node (lf 97318524510375) (lf 1035930179480633402) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107603027) (lf 116556286525524) (lf 6107603027) (lf 6107603027)) (node (lf 17114783959) (lf 6936804515414115024916) (lf 17114783959) (lf 17114783959))) (node (node (lf 11879456909) (lf 113258758275150) (lf 11879456909) (lf 11879456909)) (node (lf 4228325415) (lf 927837188803641390) (lf 4228325415) (lf 4228325415)) (node (lf 103972048137830297584074776) (lf 1144039658134306916) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3211529) (lf 1044925284241702948) (lf 3211529) (lf 3211529))) (node (node (lf 102815008776331) (lf 1144052852743716988) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341883) (lf 98963563429940) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394278) (lf 127558583844968) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227973) (lf 6936804530807277813808) (lf 3227973) (lf 3227973))) (node (node (lf 8486285992611741450374) (lf 116554675683356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 9371981919621785370682) (lf 5973352521) (lf 5973352521)) (node (lf 1144045712428351662) (lf 6051198665889813790732) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3424627) (lf 140752254009424) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1384593) (lf 927837189810274350) (lf 1384593) (lf 1384593)) (node (lf 8781505959233624260750) (lf 1135023664934125652) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510599237843) (lf 1144031961552781398) (lf 121510599237843) (lf 121510599237843)) (node (lf 2089211) (lf 720660612841160726) (lf 2089211) (lf 2089211))) (node (node (lf 14161207443) (lf 1144030862511161428) (lf 14161207443) (lf 14161207443)) (node (lf 101716906541208) (lf 1144009971320176686) (lf 101716906541208) (lf 101716906541208)) (node (lf 16913244372) (lf 124805308317708) (lf 16913244372) (lf 16913244372)) (node (lf 3195157) (lf 120958628397112) (lf 3195157) (lf 3195157))) (node (node (lf 105014166282395) (lf 810743593928343580) (lf 105014166282395) (lf 105014166282395)) (node (lf 1441185969646010416) (lf 9371981916323250487348) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 108807456308923179341512744) (lf 1022418282294476848) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424597) (lf 990910677089189936) (lf 3424597) (lf 3424597))) (node (node (lf 11879653543) (lf 125351037190172) (lf 11879653543) (lf 11879653543)) (node (lf 1695947) (lf 963883578008715342) (lf 1695947) (lf 1695947)) (node (lf 811059) (lf 7969840193544191967244) (lf 811059) (lf 811059)) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 102263641554972) (lf 1597575) (lf 1597575)) (node (lf 12550791339) (lf 138546787516444) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 1144027563506466894) (lf 1695823) (lf 1695823)) (node (lf 8389599349) (lf 990883187016384526) (lf 8389599349) (lf 8389599349))) (node (node (lf 9887580933094851559428) (lf 98964972961844) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 29140480991253) (lf 1135032461027147876) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 126451354222682) (lf 1761367) (lf 1761367)) (node (lf 1720444884832141374) (lf 828750302701617178) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 118208171532435) (lf 8926462048) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150620029082) (lf 837768494254080052) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859779) (lf 124805308383252) (lf 1859779) (lf 1859779)) (node (lf 3162407) (lf 1044949473497514064) (lf 3162407) (lf 3162407))) (node (node (lf 10805821584) (lf 1035926877187244060) (lf 10805821584) (lf 10805821584)) (node (lf 13490495683) (lf 954865383637680186) (lf 13490495683) (lf 13490495683)) (node (lf 1958115) (lf 882808887701962812) (lf 1958115) (lf 1958115)) (node (lf 3408225) (lf 140752253812792) (lf 3408225) (lf 3408225)))) (node (node (node (lf 122887) (lf 139646903238684) (lf 122887) (lf 122887)) (node (lf 103365905563788) (lf 98966650486836) (lf 103365905563788) (lf 103365905563788)) (node (lf 16040714383) (lf 1035944469373648980) (lf 16040714383) (lf 16040714383)) (node (lf 2023543) (lf 720660612706942996) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 102263642062906) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 810743597954924590) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577650839) (lf 8053981280) (lf 16577650839) (lf 16577650839)) (node (lf 2105598) (lf 990896381961420826) (lf 2105598) (lf 2105598))) (node (node (lf 10805780629) (lf 1135033558861054054) (lf 10805780629) (lf 10805780629)) (node (lf 139100906021045) (lf 954862084565925940) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731273252903) (lf 124805576917028) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 990888686185218086) (lf 3440955) (lf 3440955))) (node (node (lf 12148056227) (lf 954876376337989660) (lf 12148056227) (lf 12148056227)) (node (lf 8486430125394151096454) (lf 1035930175722487866) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735143) (lf 1044953869060997208) (lf 8523735143) (lf 8523735143)) (node (lf 3342697) (lf 990910678028714046) (lf 3342697) (lf 3342697)))) (node (node (node (lf 598041) (lf 125354929856612) (lf 598041) (lf 598041)) (node (lf 97318524477583) (lf 954876381304094798) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916739) (lf 1144030862041350228) (lf 14295916739) (lf 14295916739)) (node (lf 66528306077753) (lf 1153022669609173012) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14027202705) (lf 1135020364855738446) (lf 14027202705) (lf 14027202705)) (node (lf 4228177943) (lf 8412670156396781273134) (lf 4228177943) (lf 4228177943)) (node (lf 119311374647496) (lf 1135033558256975974) (lf 119311374647496) (lf 119311374647496)) (node (lf 3326217) (lf 1044926383753330726) (lf 3326217) (lf 3326217))) (node (node (lf 102265185853578) (lf 102265185058844) (lf 102265185853578) (lf 102265185853578)) (node (lf 140200551866543) (lf 1026919677798645812) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243941) (lf 846766896543399972) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162439) (lf 7305757426680649449520) (lf 3162439) (lf 3162439))) (node (node (lf 1384489) (lf 116556286296092) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 1135009369001230394) (lf 14027399367) (lf 14027399367)) (node (lf 13577312605488510992464) (lf 828750301762093068) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3252619))) (node (node (node (lf 1646761) (lf 95666438012974) (lf 1646761) (lf 1646761)) (node (lf 7583703057) (lf 117658348290134) (lf 7583703057) (lf 7583703057)) (node (lf 121510599237829) (lf 9371981935014948159574) (lf 121510599237829) (lf 121510599237829)) (node (lf 14020088513050675347516) (lf 1044923084547358742) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1220629) (lf 117656670568534) (lf 1220629) (lf 1220629)) (node (lf 12416516248) (lf 1135002771931267118) (lf 12416516248) (lf 12416516248)) (node (lf 17114456223) (lf 140754333827084) (lf 17114456223) (lf 17114456223)) (node (lf 3326229) (lf 936852087324147772) (lf 3326229) (lf 3326229))) (node (node (lf 10805829783) (lf 963865983540641820) (lf 10805829783) (lf 10805829783)) (node (lf 175926021652528) (lf 1135006070466347060) (lf 175926021652528) (lf 175926021652528)) (node (lf 1049465172316979368) (lf 1022425978875985968) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3359063) (lf 7010609525898806263864) (lf 3359063) (lf 3359063))) (node (node (lf 12416524453) (lf 138546787336220) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 113257751461966) (lf 13893197963) (lf 13893197963)) (node (lf 2056437) (lf 990900779068473356) (lf 2056437) (lf 2056437)) (lf 3539325))))) (node (node (node (node (node (lf 286731) (lf 3473791) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 138546787385372) (lf 1400875) (lf 1400875)) (node (lf 13624713357) (lf 113257751511118) (lf 13624713357) (lf 13624713357)) (node (lf 2023651) (lf 990873291411587086) (lf 2023651) (lf 2023651))) (node (node (lf 9597722763) (lf 927840488210939956) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 10604118106) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 1144031961552978006) (lf 134704738771093) (lf 134704738771093)) (node (lf 141304224719037) (lf 1153018271696814102) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 83418980732527781374738436) (lf 1144031962157006934) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665754) (lf 1135002771931398190) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193520556769360) (lf 1022408384407977998) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293463) (lf 936853186835775550) (lf 3293463) (lf 3293463))) (node (node (lf 10671579287) (lf 95665028186140) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 927843784262795322) (lf 13356277955) (lf 13356277955)) (node (lf 893027) (lf 855785090914435128) (lf 893027) (lf 893027)) (node (lf 3227993) (lf 990896383974686776) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597587) (lf 9060433948) (lf 1597587) (lf 1597587)) (node (lf 12685025451) (lf 810743601041932334) (lf 12685025451) (lf 12685025451)) (node (lf 114912858300615) (lf 963886876006727764) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389566549) (lf 990893082621181966) (lf 8389566549) (lf 8389566549))) (node (node (lf 1171471) (lf 1144013270325116980) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 10604183664) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384979) (lf 139646433427546) (lf 14564384979) (lf 14564384979)) (node (lf 17249067247) (lf 140748227035162) (lf 17249067247) (lf 17249067247))) (node (node (lf 1253401) (lf 125353251962980) (lf 1253401) (lf 1253401)) (node (lf 4094124085) (lf 7896134304032744914996) (lf 4094124085) (lf 4094124085)) (node (lf 107598678076773038304280612) (lf 124809334915092) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375413) (lf 127558114082920) (lf 3375413) (lf 3375413))) (node (node (lf 11208532131) (lf 927843783054671900) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 8486466146488078221370) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056395) (lf 120958896332860) (lf 2056395) (lf 2056395)) (node (lf 3391845) (lf 1153030368875036732) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1237127) (lf 102265185673274) (lf 1237127) (lf 1237127)) (node (lf 34637904994343) (lf 1135006072748081204) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192721) (lf 8486529211176512684116) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523800679) (lf 936836693356052500) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957261) (lf 954876379626373198) (lf 5435957261) (lf 5435957261)) (node (lf 6936804533563976614036) (lf 837765194645454894) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426882133) (lf 1144052852273938528) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260675) (lf 8560226083593100328986) (lf 3260675) (lf 3260675))) (node (node (lf 14564139161) (lf 138547391594608) (lf 14564139161) (lf 14564139161)) (node (lf 516155) (lf 8486466143189543338036) (lf 516155) (lf 516155)) (node (lf 131407277777063) (lf 124807187529788) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375425) (lf 8560136018197622521894) (lf 3375425) (lf 3375425))) (node (node (lf 15369412773) (lf 1035941170838618140) (lf 15369412773) (lf 15369412773)) (node (lf 4899528773) (lf 8486529196882861523002) (lf 4899528773) (lf 4899528773)) (node (lf 7449731119) (lf 17181925596) (lf 7449731119) (lf 7449731119)) (node (lf 3375473) (lf 1153049061109858372) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1384583) (lf 10604306552) (lf 1384583) (lf 1384583)) (node (lf 105015105872015) (lf 1144027565653999694) (lf 105015105872015) (lf 105015105872015)) (node (lf 1744981) (lf 1135024762163773526) (lf 1744981) (lf 1744981)) (node (lf 13872496543862660726840) (lf 990896381558767636) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1812127763) (lf 1026937272199315540) (lf 1812127763) (lf 1812127763)) (node (lf 3825639465) (lf 963865985285799982) (lf 3825639465) (lf 3825639465)) (node (lf 119311240331416) (lf 138546787582064) (lf 119311240331416) (lf 119311240331416)) (node (lf 3326221) (lf 936845490254381104) (lf 3326221) (lf 3326221))) (node (node (lf 33537051025421) (lf 10603986972) (lf 33537051025421) (lf 33537051025421)) (node (lf 139650796044446) (lf 1144013269855109172) (lf 139650796044446) (lf 139650796044446)) (node (lf 62129454243881) (lf 140754334023716) (lf 62129454243881) (lf 62129454243881)) (node (lf 3342663) (lf 1153024870511509552) (lf 3342663) (lf 3342663))) (node (node (lf 3288670245) (lf 1026938369496236060) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 954876377143345230) (lf 15638012101) (lf 15638012101)) (node (lf 974965) (lf 140748226920460) (lf 974965) (lf 974965)) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 10604290076) (lf 1138821) (lf 1138821)) (node (lf 3959775267) (lf 125352379449372) (lf 3959775267) (lf 3959775267)) (node (lf 14832771213) (lf 1026933972792016974) (lf 14832771213) (lf 14832771213)) (node (lf 2056403) (lf 990876589946519566) (lf 2056403) (lf 2056403))) (node (node (lf 10403045515) (lf 963869282075574279) (lf 10403045515) (lf 10403045515)) (node (lf 12550840499) (lf 10604118112) (lf 12550840499) (lf 12550840499)) (node (lf 134704470204565) (lf 7516979290) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153060609606975676) (lf 990896381692985366) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 117110136316053) (lf 125353251864666) (lf 117110136316053) (lf 117110136316053)) (node (lf 105016045559987) (lf 9372080992216517935150) (lf 105016045559987) (lf 105016045559987)) (node (lf 193520556769360) (lf 1022421578547707918) (lf 193520556769360) (lf 193520556769360)) (node (lf 3522845) (lf 140750240350270) (lf 3522845) (lf 3522845))) (node (node (lf 10671546511) (lf 837768490630152220) (lf 10671546511) (lf 10671546511)) (node (lf 14161633475) (lf 927843785873408058) (lf 14161633475) (lf 14161633475)) (node (lf 909387) (lf 972878681226281016) (lf 909387) (lf 909387)) (node (lf 3391835) (lf 1153029269094957112) (lf 3391835) (lf 3391835)))) (node (node (node (lf 172037) (lf 126452897726492) (lf 172037) (lf 172037)) (node (lf 12684976269) (lf 95668115603502) (lf 12684976269) (lf 12684976269)) (node (lf 114912858267791) (lf 1026937269984641108) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852433461) (lf 1153025967741452302) (lf 7852433461) (lf 7852433461))) (node (node (lf 96217938911371) (lf 963872583899070522) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740181) (lf 139648580960376) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 125352379449440) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783935) (lf 6936804518712649908250) (lf 17114783935) (lf 17114783935))) (node (node (lf 3825410069) (lf 1144039658604183652) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860085) (lf 9298086853637220974644) (lf 68723570860085) (lf 68723570860085)) (node (lf 134705543946405) (lf 846759199962005526) (lf 134705543946405) (lf 134705543946405)) (node (lf 3359031) (lf 1153018272636338212) (lf 3359031) (lf 3359031))) (node (node (lf 8338730055520019054755) (lf 102261024309276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 9371909862027747311674) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389533805) (lf 972881979761164350) (lf 8389533805) (lf 8389533805)) (node (lf 3359079) (lf 8560262131081817030716) (lf 3359079) (lf 3359079)))) (node (node (node (lf 335879) (lf 116558836834388) (lf 335879) (lf 335879)) (node (lf 91276186993368266130636814) (lf 102265185321018) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912791167120) (lf 1035944470044786772) (lf 114912791167120) (lf 114912791167120)) (node (lf 974951) (lf 6936768486617095995412) (lf 974951) (lf 974951))) (node (node (lf 11879456911) (lf 113258623926350) (lf 11879456911) (lf 11879456911)) (node (lf 9002857884217955877012) (lf 9371783754641110941742) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426865689) (lf 9371981942711529554020) (lf 66526426865689) (lf 66526426865689)) (node (lf 3547567) (lf 1153049058291286042) (lf 3547567) (lf 3547567))) (node (node (lf 50029725442067) (lf 138547391594616) (lf 50029725442067) (lf 50029725442067)) (node (lf 1040447) (lf 9371909858729212428340) (lf 1040447) (lf 1040447)) (node (lf 131407143297191) (lf 124808529707088) (lf 131407143297191) (lf 131407143297191)) (node (lf 3547567) (lf 1153035864956862502) (lf 3547567) (lf 3547567))) (node (node (lf 88859811084653856798556166) (lf 1144027563506122780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416069) (lf 1035930176393625658) (lf 5436416069) (lf 5436416069)) (node (lf 17114718415) (lf 990869992742436876) (lf 17114718415) (lf 17114718415)) (node (lf 3482023) (lf 1153049061244076102) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1384581) (lf 139648581034110) (lf 1384581) (lf 1384581)) (node (lf 8781442908838841073806) (lf 1026937273877037140) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308436063486623812) (lf 117655261151318) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007707) (lf 1153035863748902932) (lf 1007707) (lf 1007707))) (node (node (lf 14161191059) (lf 116557159006292) (lf 14161191059) (lf 14161191059)) (node (lf 8120639529) (lf 95665028546606) (lf 8120639529) (lf 8120639529)) (node (lf 12765696388194831515674) (lf 15235022971) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260687) (lf 855785095008075832) (lf 3260687) (lf 3260687))) (node (node (lf 1279055281468375052) (lf 10604183580) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4228358193) (lf 1035926877858742324) (lf 4228358193) (lf 4228358193)) (node (lf 62129454227497) (lf 1022425978204897318) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244369) (lf 1153029268558086192) (lf 3244369) (lf 3244369))) (node (node (lf 7046832169) (lf 1135024762163740700) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 963883576398102606) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 7010591487311040937996) (lf 974947) (lf 974947)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 98964972404764) (lf 1138823) (lf 1138823)) (node (lf 1532075) (lf 126451891093532) (lf 1532075) (lf 1532075)) (node (lf 120960239353996) (lf 1135020364117442638) (lf 120960239353996) (lf 120960239353996)) (node (lf 1728691) (lf 936836692953399310) (lf 1728691) (lf 1728691))) (node (node (lf 13624369291) (lf 1026919680013271092) (lf 13624369291) (lf 13624369291)) (node (lf 12550824083) (lf 1035953269224816740) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 1035953265466703962) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089087) (lf 140752253534230) (lf 2089087) (lf 2089087))) (node (node (lf 954862087250813060) (lf 138547391594586) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015911276699) (lf 837768492777685044) (lf 105015911276699) (lf 105015911276699)) (node (lf 811043) (lf 1044959917650018318) (lf 811043) (lf 811043)) (node (lf 3260709) (lf 140750777221190) (lf 3260709) (lf 3260709))) (node (node (lf 88521290481808) (lf 98962086723612) (lf 88521290481808) (lf 88521290481808)) (node (lf 11953940559313576148996) (lf 8412670162993851039802) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1007659) (lf 140749837197368) (lf 1007659) (lf 1007659)) (node (lf 3539291) (lf 1153035866164822072) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1220741) (lf 9060679708) (lf 1220741) (lf 1220741)) (node (lf 12684927117) (lf 927840489888661556) (lf 12684927117) (lf 12684927117)) (node (lf 13893197967) (lf 1135023662652145748) (lf 13893197967) (lf 13893197967)) (node (lf 16443547861) (lf 140752253468686) (lf 16443547861) (lf 16443547861))) (node (node (lf 7600842263877932630150) (lf 102263507779642) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916265447589) (lf 7896017207143898185774) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 126451891093600) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249059068) (lf 7010609509406131847194) (lf 17249059068) (lf 17249059068))) (node (node (lf 10805780631) (lf 126451354222599) (lf 10805780631) (lf 10805780631)) (node (lf 8389107741) (lf 954862083492184116) (lf 8389107741) (lf 8389107741)) (node (lf 9003056068993060733092) (lf 124805308432410) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522871) (lf 1153040262869221412) (lf 3522871) (lf 3522871))) (node (node (lf 88255274414891845003001860) (lf 102262634922012) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 102262098313274) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523751535) (lf 1044959922079203408) (lf 8523751535) (lf 8523751535)) (node (lf 3178857) (lf 7674728344649111994430) (lf 3178857) (lf 3178857)))) (node (node (node (lf 335889) (lf 10604306522) (lf 335889) (lf 335889)) (node (lf 105015240155307) (lf 102265185501242) (lf 105015240155307) (lf 105015240155307)) (node (lf 5704933443) (lf 1135023662652325972) (lf 5704933443) (lf 5704933443)) (node (lf 16577781975) (lf 7010591491709087449108) (lf 16577781975) (lf 16577781975))) (node (node (lf 14026940557) (lf 113258624122958) (lf 14026940557) (lf 14026940557)) (node (lf 4228325399) (lf 9298086850338686091310) (lf 4228325399) (lf 4228325399)) (node (lf 103972048137830297449857048) (lf 1135032458745413732) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3227913) (lf 140748495519780) (lf 3227913) (lf 3227913))) (node (node (lf 837756402512576650) (lf 1144052852877934716) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705583) (lf 98964100300852) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076843046387410583718) (lf 17181728928) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260741) (lf 1153022671488221232) (lf 3260741) (lf 3260741))) (node (node (lf 1035920284480454790) (lf 1026937269984591900) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047094345) (lf 102262635364410) (lf 7047094345) (lf 7047094345)) (node (lf 62129722695729) (lf 720658413146783756) (lf 62129722695729) (lf 62129722695729)) (node (lf 3473779) (lf 1044956074325377112) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1646737) (lf 954858787440328750) (lf 1646737) (lf 1646737)) (node (lf 1450033) (lf 1144030864188883028) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 8486529212276024311894) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056379) (lf 891800697216483350) (lf 2056379) (lf 2056379))) (node (node (lf 12013756563) (lf 117656670388310) (lf 12013756563) (lf 12013756563)) (node (lf 12416614568) (lf 1026916379263762478) (lf 12416614568) (lf 12416614568)) (node (lf 17114521807) (lf 846753702403866636) (lf 17114521807) (lf 17114521807)) (node (lf 3227925) (lf 1044936279357980728) (lf 3227925) (lf 3227925))) (node (node (lf 10805829787) (lf 837765192095219740) (lf 10805829787) (lf 10805829787)) (node (lf 1441185969646010416) (lf 98964100481076) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 108807751456828358694338600) (lf 846773493613166640) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473749) (lf 1153040263674527792) (lf 3473749) (lf 3473749))) (node (node (lf 12416524455) (lf 126450683035676) (lf 12416524455) (lf 12416524455)) (node (lf 1663171) (lf 9371909873022863589454) (lf 1663171) (lf 1663171)) (node (lf 679987) (lf 1153024868095590412) (lf 679987) (lf 679987)) (lf 3441021)))) (node (node (node (node (lf 1204363) (lf 113258757996572) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 139646433361948) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 9372081009808703979598) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121131109) (lf 1153012773601722382) (lf 8121131109) (lf 8121131109))) (node (node (lf 1206973497100812292) (lf 98964099989511) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 33538930286629) (lf 1144039660281905252) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106587159) (lf 8053981274) (lf 48934106587159) (lf 48934106587159)) (node (lf 1720444884832075838) (lf 846764701211131930) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 711652314142883974) (lf 8053850119) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9224227824150619963546) (lf 837768494790950964) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859747) (lf 1022407285298987028) (lf 1859747) (lf 1859747)) (node (lf 3309863) (lf 140751448309840) (lf 3309863) (lf 3309863))) (node (node (lf 88521290481808) (lf 98963563118620) (lf 88521290481808) (lf 88521290481808)) (node (lf 14295802051) (lf 9298113878533520130106) (lf 14295802051) (lf 14295802051)) (node (lf 1958091) (lf 891816086956720188) (lf 1958091) (lf 1958091)) (node (lf 3440993) (lf 1153049060304551992) (lf 3440993) (lf 3440993)))) (node (node (node (lf 188423) (lf 139647037456412) (lf 188423) (lf 188423)) (node (lf 103365502861452) (lf 1026919681690992692) (lf 103365502861452) (lf 103365502861452)) (node (lf 8781587041621250719886) (lf 116555749523540) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523817079) (lf 738678309751390228) (lf 8523817079) (lf 8523817079))) (node (node (lf 1140973581) (lf 1135009369605242938) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025317) (lf 9297969756748374245422) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 138546787516512) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105596) (lf 1153025968546758682) (lf 2105596) (lf 2105596))) (node (node (lf 12416393365) (lf 8053981189) (lf 12416393365) (lf 12416393365)) (node (lf 16980091067) (lf 954862085102796852) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563847118798918) (lf 124805711134758) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473723) (lf 8560081975002093977638) (lf 3473723) (lf 3473723))) (node (node (lf 15369281699) (lf 963883575726948380) (lf 15369281699) (lf 15369281699)) (node (lf 8486466154191170060422) (lf 102262098362426) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927759) (lf 140751984681048) (lf 7449927759) (lf 7449927759)) (node (lf 3359083) (lf 8560262132181328658494) (lf 3359083) (lf 3359083)))) (node (node (node (lf 598057) (lf 126454441500774) (lf 598057) (lf 598057)) (node (lf 131403519221927) (lf 113260301598798) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916691) (lf 9372081013107238862932) (lf 14295916691) (lf 14295916691)) (node (lf 66527500640313) (lf 7010609506107596963860) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7674638256168252850316) (lf 1144027564110495822) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11437512784544570687526) (lf 954858786567913518) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 977398781112287384) (lf 1144040757645934694) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3178765) (lf 140748629737510) (lf 3178765) (lf 3178765))) (node (node (lf 102264984453258) (lf 113260301500444) (lf 102264984453258) (lf 102264984453258)) (node (lf 140200551866527) (lf 1035926877187604532) (lf 140200551866527) (lf 140200551866527)) (node (lf 66527500755045) (lf 1022420480512458788) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211591) (lf 7674692308155511570480) (lf 3211591) (lf 3211591))) (node (node (lf 2751782949) (lf 1135023662652096540) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 1144016568390189114) (lf 14564270279) (lf 14564270279)) (node (lf 13577312605488510992432) (lf 846764700271607820) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3375481))) (node (node (node (lf 7379454317793767374980) (lf 95666438078510) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11216124826914795094032) (lf 117658348355670) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134705007239381) (lf 117655798153302) (lf 134705007239381) (lf 134705007239381)) (node (lf 1711436586065756220) (lf 140748227002390) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 46731190542357) (lf 117656670634070) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716906541208) (lf 1144009971320225838) (lf 101716906541208) (lf 101716906541208)) (node (lf 17047404750) (lf 1022398488803180558) (lf 17047404750) (lf 17047404750)) (node (lf 3162391) (lf 972880884343177276) (lf 3162391) (lf 3162391))) (node (node (lf 105014166282383) (lf 95663551791132) (lf 105014166282383) (lf 105014166282383)) (node (lf 175925887434800) (lf 1144013269855305780) (lf 175925887434800) (lf 175925887434800)) (node (lf 1049465172316979368) (lf 1044959919931719728) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3424599) (lf 7969840217733447778360) (lf 3424599) (lf 3424599))) (node (node (lf 15637749925) (lf 125351037239324) (lf 15637749925) (lf 15637749925)) (node (lf 14027415749) (lf 1135020364117262414) (lf 14027415749) (lf 14027415749)) (node (lf 2007267) (lf 990906276626694156) (lf 2007267) (lf 2007267)) (lf 3359103))))) (node (node (node (node (node (lf 548875) (lf 3506559) (lf 548875) (lf 548875)) (node (lf 3154468899) (lf 139646433230876) (lf 3154468899) (lf 3154468899)) (node (lf 14832722061) (lf 1135020364117311566) (lf 14832722061) (lf 14832722061)) (node (lf 2023635) (lf 1153002877996924942) (lf 2023635) (lf 2023635))) (node (node (lf 10403029131) (lf 927840488345157684) (lf 10403029131) (lf 10403029131)) (node (lf 434227) (lf 10604183642) (lf 434227) (lf 434227)) (node (lf 134705007206597) (lf 9372081014206750490710) (lf 134705007206597) (lf 134705007206597)) (node (lf 141304224522429) (lf 990893083158052886) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 83418980840614172431630340) (lf 6443188229) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550600218) (lf 1144009971320356910) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 23623114840) (lf 1022413881966198798) (lf 23623114840) (lf 23623114840)) (node (lf 3326231) (lf 972881983854805054) (lf 3326231) (lf 3326231))) (node (node (lf 105014032031887) (lf 95665565057052) (lf 105014032031887) (lf 105014032031887)) (node (lf 13624713411) (lf 8412643141396086767674) (lf 13624713411) (lf 13624713411)) (node (lf 893003) (lf 1022424879901212728) (lf 893003) (lf 893003)) (node (lf 3277145) (lf 8560145035292481929272) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597603) (lf 8926265372) (lf 1597603) (lf 1597603)) (node (lf 11879669901) (lf 837765198806204462) (lf 11879669901) (lf 11879669901)) (node (lf 14027448523) (lf 9298122900026426048596) (lf 14027448523) (lf 14027448523)) (node (lf 8389566517) (lf 1153022669206519822) (lf 8389566517) (lf 8389566517))) (node (node (lf 9961448974183116652550) (lf 927843786880041018) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337364) (lf 138549069316208) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384967) (lf 1144052852273938522) (lf 14564384967) (lf 14564384967)) (node (lf 141304358887615) (lf 6936768489915630878746) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1677910037) (lf 125353252028516) (lf 1677910037) (lf 1677910037)) (node (lf 4094124061) (lf 927840485727911988) (lf 4094124061) (lf 4094124061)) (node (lf 134705812644037) (lf 1044959918052671508) (lf 134705812644037) (lf 134705812644037)) (node (lf 3391797) (lf 17181671584) (lf 3391797) (lf 3391797))) (node (node (lf 12013838499) (lf 954865381221548060) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 963872582355566650) (lf 1630279) (lf 1630279)) (node (lf 1663147) (lf 1044938474623098940) (lf 1663147) (lf 1663147)) (node (lf 3424613) (lf 7969930291925018607676) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1368199) (lf 102265185689658) (lf 1368199) (lf 1368199)) (node (lf 26941189316623) (lf 1144013272002838580) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396644407632502259728) (lf 1026937271326900308) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800663) (lf 972865490375082004) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436219409) (lf 963883578881130574) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759972) (lf 837765195719196718) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769431) (lf 1035953266137808996) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293443) (lf 1153035864151556122) (lf 3293443) (lf 3293443))) (node (node (lf 7969822190145161576596) (lf 138547525812336) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341807) (lf 963869283820683316) (lf 4228341807) (lf 4228341807)) (node (lf 135805324288199) (lf 124807321747518) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408193) (lf 1153024869840420902) (lf 3408193) (lf 3408193))) (node (node (lf 8412526037914533249156) (lf 113257214492700) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 1026922977138868282) (lf 5436416071) (lf 5436416071)) (node (lf 17114718439) (lf 140753059471464) (lf 17114718439) (lf 17114718439)) (node (lf 3408241) (lf 1153035867104346182) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1646727) (lf 138549069389948) (lf 1646727) (lf 1646727)) (node (lf 131404458746023) (lf 963886879093735508) (lf 131404458746023) (lf 131404458746023)) (node (lf 48933972369429) (lf 1144031961552732246) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872496542763149099064) (lf 1153025968144105492) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10134659219) (lf 1026937269984591879) (lf 10134659219) (lf 10134659219)) (node (lf 8120639541) (lf 9298122879135705120814) (lf 8120639541) (lf 8120639541)) (node (lf 1558312547387064394) (lf 139646433427568) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3162383) (lf 120958091526192) (lf 3162383) (lf 3162383))) (node (node (lf 33537050976269) (lf 125354929586204) (lf 33537050976269) (lf 33537050976269)) (node (lf 1144019321196232862) (lf 8486529193584326639668) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500754985) (lf 1022413883576811558) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359055) (lf 990896383437815856) (lf 3359055) (lf 3359055))) (node (node (lf 3825541157) (lf 1035945568885194780) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 8412670173988967317582) (lf 14564335817) (lf 14564335817)) (node (lf 958563) (lf 6936768482219049484300) (lf 958563) (lf 958563)) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 10604306460) (lf 1204357) (lf 1204357)) (node (lf 3959775243) (lf 1135032458745249820) (lf 3959775243) (lf 3959775243)) (node (lf 14832672909) (lf 1035941171509903438) (lf 14832672909) (lf 14832672909)) (node (lf 2056371) (lf 8559982882616152113166) (lf 2056371) (lf 2056371))) (node (node (lf 11476787339) (lf 98964972716084) (lf 11476787339) (lf 11476787339)) (node (lf 12148170915) (lf 10604183648) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834406084) (lf 8053850202) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445872513900345000124) (lf 1153025968278323222) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 810731505810817156) (lf 8926396506) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559963) (lf 7600896326860307644468) (lf 105016045559963) (lf 105016045559963)) (node (lf 827491) (lf 1022425976594284558) (lf 827491) (lf 827491)) (node (lf 3178789) (lf 140750643003460) (lf 3178789) (lf 3178789))) (node (node (lf 12819095703) (lf 927840484519739420) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 7896161328929044070458) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909355) (lf 120958627897400) (lf 909355) (lf 909355)) (node (lf 3440987) (lf 990900782021263416) (lf 3440987) (lf 3440987)))) (node (node (node (lf 303109) (lf 8926396444) (lf 303109) (lf 303109)) (node (lf 12685025445) (lf 95668115734574) (lf 12685025445) (lf 12685025445)) (node (lf 16040730831) (lf 1035944469373599828) (lf 16040730831) (lf 16040730831)) (node (lf 16980549861) (lf 1153029266276384782) (lf 16980549861) (lf 16980549861))) (node (node (lf 113811198828687) (lf 102263641866298) (lf 113811198828687) (lf 113811198828687)) (node (lf 103915996995749) (lf 1144052854421438588) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441649815) (lf 1135032458745249888) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114718399) (lf 7010591495007622332442) (lf 17114718399) (lf 17114718399))) (node (node (lf 5972893717) (lf 1144039658738401380) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860061) (lf 9371873829932193398836) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099005867797004484) (lf 124809334931478) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3408183) (lf 7010591500505180471332) (lf 3408183) (lf 3408183))) (node (node (lf 1351717) (lf 1026922976333217820) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 102261024571450) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501029) (lf 140752723673156) (lf 8389501029) (lf 8389501029)) (node (lf 3408231) (lf 1153040264479834172) (lf 3408231) (lf 3408231)))) (node (node (node (lf 598023) (lf 117658348462166) (lf 598023) (lf 598023)) (node (lf 91277957943850287122169894) (lf 102265185370170) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 1035944470581657684) (lf 1728595) (lf 1728595)) (node (lf 974935) (lf 990888684977258516) (lf 974935) (lf 974935))) (node (node (lf 14026940559) (lf 1026933973664432206) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424645268) (lf 7822347324439237607470) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103971162662587912732344344) (lf 125352379547748) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3383707) (lf 828752502127525924) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 138547525812344) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341871) (lf 98962489688116) (lf 8523341871) (lf 8523341871)) (node (lf 135805189808295) (lf 124809066578008) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178821) (lf 140752253665318) (lf 3178821) (lf 3178821))) (node (node (lf 127005338427555) (lf 963886874261880860) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286981) (lf 1035930176930496570) (lf 5973286981) (lf 5973286981)) (node (lf 17114718383) (lf 1152999579327774732) (lf 17114718383) (lf 17114718383)) (node (lf 3359091) (lf 990910679236673616) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1646725) (lf 810743599364210734) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715651726) (lf 116558836662356) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308436063486623764) (lf 117655798022230) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007675) (lf 140752253517844) (lf 1007675) (lf 1007675))) (node (node (lf 10403111059) (lf 116556286296071) (lf 10403111059) (lf 10403111059)) (node (lf 8120639541) (lf 95665565417518) (lf 8120639541) (lf 8120639541)) (node (lf 12765696388194831515674) (lf 138001326563388) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326223) (lf 936849888300892216) (lf 3326223) (lf 3326223))) (node (node (lf 88521357615255) (lf 138549069316124) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228325425) (lf 1035926878395613236) (lf 4228325425) (lf 4228325425)) (node (lf 66527500738633) (lf 1044959919260631078) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375445) (lf 1153030368069730352) (lf 3375445) (lf 3375445))) (node (node (lf 7046897705) (lf 1144031961552699420) (lf 7046897705) (lf 7046897705)) (node (lf 6107553867) (lf 8412679181188222074958) (lf 6107553867) (lf 6107553867)) (node (lf 974931) (lf 990893082486964236) (lf 974931) (lf 974931)) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 98965106622492) (lf 1204359) (lf 1204359)) (node (lf 1400971) (lf 1135033558256893980) (lf 1400971) (lf 1400971)) (node (lf 120959836651660) (lf 1144027563506401358) (lf 120959836651660) (lf 120959836651660)) (node (lf 9224480056518695862450) (lf 140748226936846) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7453250302387237781643) (lf 1026919677798285319) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 837768498751226002) (lf 125354929684580) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9003002017000365523092) (lf 125351842578522) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884832141422) (lf 1153049058022850582) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1237015) (lf 138547525812314) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 837768493180338228) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876195) (lf 140752723230734) (lf 1876195) (lf 1876195)) (node (lf 3309861) (lf 972891879459455056) (lf 3309861) (lf 3309861))) (node (node (lf 88521290481808) (lf 98962489376796) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926681115941660810297348) (lf 8486457139288823463994) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 614443) (lf 140752723574840) (lf 614443) (lf 614443)) (node (lf 3318163) (lf 990910677626060856) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1351813) (lf 138547391594524) (lf 1351813) (lf 1351813)) (node (lf 103365905563812) (lf 963869286907691060) (lf 103365905563812) (lf 103365905563812)) (node (lf 16040714439) (lf 1144030862041104468) (lf 16040714439) (lf 16040714439)) (node (lf 16443547829) (lf 1153049057485979662) (lf 16443547829) (lf 16443547829))) (node (node (lf 7600842271574581174406) (lf 102263641997370) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103916265447573) (lf 810743596478529582) (lf 103916265447573) (lf 103916265447573)) (node (lf 16577650887) (lf 1135033558256894048) (lf 16577650887) (lf 16577650887)) (node (lf 17249059068) (lf 7969840201240773361690) (lf 17249059068) (lf 17249059068))) (node (node (lf 12416393367) (lf 126452897808486) (lf 12416393367) (lf 12416393367)) (node (lf 68723570810909) (lf 8412670159695316156468) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099004218327990436) (lf 846761398985261082) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359035) (lf 1153049058962374692) (lf 3359035) (lf 3359035))) (node (node (lf 10773348927598900822020) (lf 1135009369000722460) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023109831) (lf 102262635184186) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 140752723771472) (lf 7584211023) (lf 7584211023)) (node (lf 3260777) (lf 7674737351848366751806) (lf 3260777) (lf 3260777)))) (node (node (node (lf 598033) (lf 10604290144) (lf 598033) (lf 598033)) (node (lf 97318524510351) (lf 102265185566778) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107619411) (lf 1144030862041284692) (lf 6107619411) (lf 6107619411)) (node (lf 139654554501334) (lf 990893083023835156) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 11879587985) (lf 113258758340686) (lf 11879587985) (lf 11879587985)) (node (lf 3825524759) (lf 954858784554647598) (lf 3825524759) (lf 3825524759)) (node (lf 119311441764553) (lf 1144039658134372452) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260681) (lf 828753601639153702) (lf 3260681) (lf 3260681))) (node (node (lf 86871821664394) (lf 95668115193884) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523341871) (lf 1135006070466101300) (lf 8523341871) (lf 8523341871)) (node (lf 9076870067985174806694) (lf 17181925536) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293509) (lf 7010609521500759752752) (lf 3293509) (lf 3293509))) (node (node (lf 1035923583082487942) (lf 1035944469373550620) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047159881) (lf 1135009369001164858) (lf 7047159881) (lf 7047159881)) (node (lf 62129722499121) (lf 720660612170072076) (lf 62129722499121) (lf 62129722499121)) (node (lf 3506547) (lf 140752254074968) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1384601) (lf 95666437832750) (lf 1384601) (lf 1384601)) (node (lf 3288719401) (lf 1026938373388664918) (lf 3288719401) (lf 3288719401)) (node (lf 119311307530389) (lf 1026938370838528086) (lf 119311307530389) (lf 119311307530389)) (node (lf 2072701) (lf 972865490509299734) (lf 2072701) (lf 2072701))) (node (node (lf 14161240211) (lf 117656670437462) (lf 14161240211) (lf 14161240211)) (node (lf 12416614552) (lf 95665028595758) (lf 12416614552) (lf 12416614552)) (node (lf 14430101663) (lf 1022435872064864268) (lf 14430101663) (lf 14430101663)) (node (lf 3277077) (lf 140749837697080) (lf 3277077) (lf 3277077))) (node (node (lf 88521357582479) (lf 927837185984806940) (lf 88521357582479) (lf 88521357582479)) (node (lf 175926021685304) (lf 1135006070466281524) (lf 175926021685304) (lf 175926021685304)) (node (lf 128108541542600) (lf 1022420481317765168) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490133) (lf 140752253747248) (lf 3490133) (lf 3490133))) (node (node (lf 15637749927) (lf 7516930076) (lf 15637749927) (lf 15637749927)) (node (lf 1663115) (lf 113256140849230) (lf 1663115) (lf 1663115)) (node (lf 111830139851395718072385586) (lf 990896381021896716) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3473789)))) (node (node (node (node (lf 1335435) (lf 116557292929052) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 138546787581980) (lf 12550758563) (lf 12550758563)) (node (lf 12322920481182758551622) (lf 963886874530332756) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8121131093) (lf 6936768483318561112078) (lf 8121131093) (lf 8121131093))) (node (node (lf 1206980094371930116) (lf 1135006070465789957) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 33538930286613) (lf 126454441312358) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106488855) (lf 138546787516506) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902529086) (lf 936836693758705690) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7895918115861830975622) (lf 9060679776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224218816401005428890) (lf 9297996781644673400884) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876069) (lf 1022418280415428628) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 120960775880792) (lf 3457327) (lf 3457327))) (node (node (lf 10805772432) (lf 98964099989532) (lf 10805772432) (lf 10805772432)) (node (lf 15369543875) (lf 9371900854828492554298) (lf 15369543875) (lf 15369543875)) (node (lf 1958059) (lf 936852083230507068) (lf 1958059) (lf 1958059)) (node (lf 3473761) (lf 7969849227131725791292) (lf 3473761) (lf 3473761)))) (node (node (node (lf 319495) (lf 95668115922990) (lf 319495) (lf 319495)) (node (lf 103365905514636) (lf 1035926880945750068) (lf 103365905514636) (lf 103365905514636)) (node (lf 1712209) (lf 116556286394452) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 792721505279934484) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473615) (lf 1135009369739460666) (lf 3288473615) (lf 3288473615)) (node (lf 134702591025301) (lf 9371756733043346669614) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 139646433362016) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162371) (lf 990900780007997466) (lf 3162371) (lf 3162371))) (node (node (lf 14563877013) (lf 8926462064) (lf 14563877013) (lf 14563877013)) (node (lf 16980091061) (lf 9371900851529957670964) (lf 16980091061) (lf 16980091061)) (node (lf 108203214782563847118798886) (lf 124806382223408) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 1153018272770555942) (lf 3506491) (lf 3506491))) (node (node (lf 12148088997) (lf 113255738097692) (lf 12148088997) (lf 12148088997)) (node (lf 8486466157489772093574) (lf 102262635233338) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7449927727) (lf 140752723837016) (lf 7449927727) (lf 7449927727)) (node (lf 3391851) (lf 1153040264614051902) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79791760605869320014184452) (lf 10604290160) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155279) (lf 113260301779022) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134467) (lf 117654187360342) (lf 14430134467) (lf 14430134467)) (node (lf 13872496543863466164312) (lf 7969840197942238478356) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1204243) (lf 963886877416013908) (lf 1204243) (lf 1204243)) (node (lf 11437512784544570687510) (lf 9298113871936450363438) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 119311374647448) (lf 1135033558257041510) (lf 119311374647448) (lf 119311374647448)) (node (lf 3195149) (lf 828759099197292592) (lf 3195149) (lf 3195149))) (node (node (lf 837756402512576650) (lf 116558836432924) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200551768223) (lf 98963563479092) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731273498665) (lf 124809335046180) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227975) (lf 7969840213335401267248) (lf 3227975) (lf 3227975))) (node (node (lf 3288670247) (lf 1144030862041055260) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 9372080998813587701818) (lf 15638012103) (lf 15638012103)) (node (lf 13577312605488510795824) (lf 936836692819181580) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3408249))) (node (node (node (lf 1006739467) (lf 1135002772535476270) (lf 1006739467) (lf 1006739467)) (node (lf 11879702697) (lf 1135024764445753430) (lf 11879702697) (lf 11879702697)) (node (lf 121510599237781) (lf 1135024762163953750) (lf 121510599237781) (lf 121510599237781)) (node (lf 1711436586065690684) (lf 990883187553255446) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 46732801155093) (lf 117655797940231) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 1026916380605972526) (lf 1531963) (lf 1531963)) (node (lf 14362984606) (lf 1022399588314824718) (lf 14362984606) (lf 14362984606)) (node (lf 3211543) (lf 120958896832572) (lf 3211543) (lf 3211543))) (node (node (lf 10805829775) (lf 95663954444316) (lf 10805829775) (lf 10805829775)) (node (lf 1597507) (lf 9372080995515052818484) (lf 1597507) (lf 1597507)) (node (lf 128108541313192) (lf 140752723509296) (lf 128108541313192) (lf 128108541313192)) (node (lf 3473751) (lf 1153024871048380472) (lf 3473751) (lf 3473751))) (node (node (lf 12416589993) (lf 126450683084828) (lf 12416589993) (lf 12416589993)) (node (lf 14832771275) (lf 1026933971449806926) (lf 14832771275) (lf 14832771275)) (node (lf 2007251) (lf 1153035863212032012) (lf 2007251) (lf 2007251)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p32263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4e3ed8712925f24b4497807ca1d73f6c1ba415b828a01f20acc15b003a056234fc5c30c8e1a7a277cfdd0c4a161c33c4499860e438c2774491892217fc24c50e9842600a2873c0790899439614a8293210d425e33985cf212d438e3a0874d0f29438633986510b8e1ac27fac66f06a63fd286fc5090e431c843c5469d8cda0d2434e50dd81ae067282ed05d0d611df63f1877ca1b71d343a0505b8e661ece3e687b28ffb19bc1a9905a8d331ff439b866b0d3217c418150d98f36141a86bc9310fdd4356337834520b5434e0ba8198a1a319d434686010631433e2ad8dc0a19b1fcc3cd47678fde1ffc3b345418a221502322c6450b761a5a865c0cd016541e61d4853c8f431e8483c50c98ab61772863c1ff05f943161f98410a1870f9403e50c188ae139a36bc6d700bd42fe0fe857ea17b115c25150bb8a9615f285cc6cf0d2d417630483188f8316d434b45998f8216623c6c6690c8e1a6a364c6c90fe11b3e33687fd10021b3c36487ef0f1a41742c3867ea16f086c2d450b587461042848c66d0f4241e43c586970d9e179484850b38ffe1e2a83cc66d09d613a42c69078a16319ac34e50af80f2065a856c5c10d3942ae3f887f30e8d1e8633487fd10021b3c36487ef0f1a42aa365c6cb0f4142ae27584e90b0e17a433c50a98b6a429e324869689bf18c424944db89b601e426f50a588b6117401447c58f161b3c3e285dea147170c335864906ae1a621fcc3fb07f200a2850c66b0cf2418484fc66b0c8a16ec34c509d840215f284dc5190b920edc32a8556a1330fcc819509786b61ac284ac1f703e214c2849c5190a3a074a3dec5990fde1ffc3de47938d961e4a848c7ef0cf1423e335908b0cf242363f786cf0f161ff4801508b87de170433585e50bd21a5c36184e6a1131fcc3c6508787ee0fd401446c38d861e32842c02502ad420e30b9081812a0e3407b8028a0ff0cf411b507d84b20a0a83dd05f100541e62f78696a0ef146c28e8028a0eb191c34b50738bba41c63f887f30f8d41be60787c4a0db16d4835c66b0d3141a628b862f0a61419e3f786cf0ffa1a5a832c21b04dd418e28b9032a0c3414c3fe505f8fc61ec217bc2f70b3115061d48540989b1ecc3e6877e8d3f19b41048355029e313434f505d8cda139c2f4867ca0b70a2c18142438b12165c2ef824308414166104828b06151a5e3358696a0af082413c824ea0ab1e2c829c7ff0fdd1c7e3e6871ea0a307442e581d4a09f011c0e885cb20211b5e3e186d6a09b0e141dd504b808e151412e81d2859f00dc0f881a5038d0b161628601059d412606b819ea08f03b40758616a08b0a3418c4f17894a12a430b4f139e223c4c1e38f169e373c6c79083d51e2d3c6e1eb83d31e353c461e483d31e21410e01a813d00f941062a583df2051153628c854d0b5140fe16482c50c6e07f42be503d859218e429383a4a06f012481b503b808e084410981d2a07307cc0f88236a06f10cc1c483b88af310cc2bc503583da07a476f82311d9d40ce33a82150b5140c62e4902f87e616a2814c047205140b6074810ea0570d842e78364a053075401383bca04f12dc2598616a04b0f6c214844ca0471aa41b28369062e172c136502180920f7c03e501f9e52176478e501d8d523ba280dc5190ce6194430b501981d20aec087501781a2065280ac3e90afd1c463f68710a01f011c807501183e24042809c1410339404602381a503a9403e0ea801100f9402e02381f303ad1d6e3f5875a8d031b3c3f786809ff319a439b873f0d9e1b2c3f7879309d213ac2f485870d01331e338862f0d19326e1f4807c926b24d434087ef0d9e1cdc3e783030b2617da49ac5850b1217dc18187d30fc61cea0cdc19b193524c63ff87368edf3ffc28247218ffe1e62361c6c91001066e5098cdd03361b3c3a287ef0d8605240a78bcd0cea19ac8078215063e0cf47fc8cda8d873374509819b0d9e1e643a287090ede2f343358931126a0c9c1a485090a0e05a40b5837906ee0f4c09780c503d6017c36a86c30e4209f42e182090d3a31367f983068edf3374509819b0d9e1fbc3b78cc719b51dbe66e8a1303361b3c3b787452016403c19e86750cd63f9c1a18ff710021b243c684e908a631342788692a01f0a345b68331069a40361718376a0171864319863119b22db462684cb08a6040423750098cea0cf4346419b8ffa1e2c33586490d361a5c1a1858d033613ac0a78bcca00f0a34166452f8a2e14ba802c7010fb61baa801c66b0b820fbc34b85ef09cd4006404874b86f21b36366874a9fff303c3cc4feb8cfe16241814cc78cd63fac33e86190c4e188c3128b6d198e31347fec1c51ff7145c1d185369ff30c8c33e862706722db27fbc66b1feb192434d4fef860a17ac7f74ff390021ce63f987389fe30a241814fef860e162433d4fed87ca15fa7f5c33514253fa6335878b0f1a1b3c36487ef100219e42c18696833719d43358697033616342e184eb1602052410d83209fcf19d410a83188f7f132c33142f78fe61efa17ac2f700ee0bd27f2c28b06113f8e14981d49fc3131c3208fdf8c420bbc3314fdd8cda114c2734fdb8e8a303e3ff87fc926f18c4349419b8c920a4c49b869b0d2e0d0c1ab85b10b822a7c5808c0f043602bc139826f03e607520ccc19900e2066a2bcc389078115de2bb807b0af1) (ReplayFast.packedGroup 6 0x466e86b8304a33319e43f790b309cd465e2e3865107ba0fac2a851958fa61e3c27351938b8e19442ab855103ee16028c8c459091d463e78e8f15083a385a8c6c1f703a1462e84484e6a3130cdc33d518787261d0c02f51858c5e1a2a8c1c7a30fb946067918f15093e39f28bfc21b04e545f617082c6a2f7023405851798d921f7a8bbc14509c945d630e855d0cc145ce101857ea1b3130c27790d8a2e31dcc3c7516f84de09c410c81d4a2db12848b5c77d0f1d45a610d8318a2cf023405c51658a2e0e8c24a9163a08e043a8b0cf291e46197477b515f838a0b1a277d0890d9213ba8aec6c10dd1456e37e86c4a2b318bc2975157811a02ca8aac7210a0d454e291846d0f571ddc3d551518c6a0e8c297514fa0aa19f28a6d0550cf1452e3b58790a29313c4345514789961412899c0d9032d444e25384e2a20f1b2c28250c189e20e9283cc3ef09cd417630f84cb0cbd4166065807ca07b131c32f5035840215fa811c0cd016d40661c283bc9fe31afc3624fef898a197a7f5c18b20453f960c581569bbb00ac88944998cde1262121c5c504851ffe01c903c8fe719a449a47ed8cd23faa3f5c517226513be33484ee8fc719a47f747e18c9641e23edc67320b91f660f790348faf19bc7f847d5807a441a12cc04704b11f363358ddc8f9719b486047c386a241623dbc13d20310c1e33783068a47143c2914103805a040a29ec5110a7906de01781b6836700bc0d941b5805e06d20d8c02f03610e560188394872700c41c9439780620e5a04ec02b0139026e015809a813f00ac04f4119807a0462083c02d020d029e01d80a6815700ec05541cd807e07321ccc031073106e601781b8820b00b408247ad8cde3f921d6c04107590ebe02083ae875701041d5469b8cd61a6a29fc5110a7d1dc63f987708f4b1fcc3d246d98ffe1b623d1c7ff0f591dee3ff877a8e5b1ffc396400b8f86002a3aac7c30ea91c563e187148dc71f0c37147618f861eda376c7c30dd91d7e3e187608ea71f6c3a947018fb61c0237ac7db0de91d363ed875e8e6b1d3439a472b8e9a1caa386c74d0e191dde3d187768e171e8c38545998f9a16623ddc7cd0f951dce3f187e08e531f8c39447598fc61dca3a1c7430eb11ee63a187ba8f131d0c3c447658e861d923cbc7970f711c8e3cb87228e3b1e5c38e47178f2e1c5a360c7ed0d811d463f687508d7f1fac35f471b8fd61c6a2fbc7d90bed1f3e3eb85f68db71f542fb46d98f9e17da02fc6db00bd1b4e36c805e8da31b4c02f46c58da2017a005c6c500151b1e363800a8d831b0400550ad8cd642b2181c66f06050c2e337830a860b19bc18243098cde0c2233cc6690cf119fe334867e89d719b427544e78cda139a274c66d09d113b633684ec8a4b143c29244258092109289ac043226944160229104a197010c865504b83e6412a827c1f1209d41460239050926f19c449b50958a2e4252826c049209941fe10a907ea08b19d48224579809215e2820c1f7208140b601a902c83a3011c0e841d3808e074a0eac04703a9076602381d8877b01241de43c180920f021ddc04907750ee602483b8877f01241df46b18ce61ac20ebc04703ad3f8e0238fe2864319d4190468f8ce21a3a0d6c51d03590e3e28d838e822700d40894111806a0442087c035021d02d602180b48173010c05c45578a32155a08fc045023d048602281208247011409140b7808602da058c043016102ce02180b2823b011408e4115806a0452298c5170a6114d628b85348aab14642aa45538a32154a2a8c5190aa1071e01b81c6874b00e41d243198cea0c6218dc67506350c7633a831c863f19d418f45338a2e14ca29bc5170a6d1a4e33886928d2319c4348468d8ce21a32345c6710d15424e02390928d7f1afc0055145812216a28a1c05f02061bcc3694e73961209e46724dd59baa38e40b08e72a283185c07c9138a27f168c110821f227b185c89dc45f08c200a289cc5a30b42025c83b51379e723d4c16b8e82884b10941c483baa26b024405951338a3a168c0e38238a26338b41238f4aa25f116424a512d8286067a895c14505e5445e00a801702ad1d063a0874d222d1a063348680a25314442df864d22554336104835522511fc686687f0a257072c29f51298b861a663348698a24f188c2d7867b8cd219ea892c34d1f113f761f78fdca247058469a4fdb9fb60dda890c20921a919f6334867c9fe308247f8511f9c9605846f2511d844a16a2829ce4b1bca05847524ddd88ae13a234cc67b20a61a623b5c7cd0ed51cde6ee81611d391a063408736a2371fec3668374a2330a2415251179012427a88ac28705c60b72884d10900bd444e02f9109013d444679885211f19443e49887448f171e2c3ff87990a091ec63d887e30ed11ea63e687a8815300ec05446d58fb61b5402f50f1a1e2017a87ac05f21ea06c23d3c7a70fc61fd212cc25903a544363c086fd8fd61bf2885c7b30f211f463f987d10bed232620e849f11911bce3f686f2a2131b7c369510781c20462882c1390239440e16f88030e631f8c39847d38fc61f4c2fb47278fe61c9a3c2c7db0f091b9e3f586e68dbf1fb436f5101828643fe06b807ca1fb036403e50fb8dbe1fb437f50f9872211b287bc05f036643d638886d2a1e70adc1a050f18daa1f6c3b650ef85320bca876c04304e5)) (q (ReplayFast.packedGroup 6 0x19842ac85690ac226044c190958a62171c2a99095034a07429b2c5b526c718f434b517d900a200c3d487730a4a19840d7917ca6c34d24402535f85821242803c28d200e0b1c09e8110a3ab16b48ea535d838a08da9adc5ad23aa4d6a3d2c7a50f8d4aae9558802a6b716b490a8986a6b315a429293530cc14d5e22c84e2a6ab15a429153538f4a1f7a921c7a924854d460a19132a69f303c835534d847e08ec0dd821700514d2e197867ea6931eec2ee53478c4e0cb433d4fff9ffe1a5a9a2c3a3092d4d0e194867ea44f19d491353418c4a19e20cdc19b196549ae1de83b9206e49aa99fc121267b03cc0788616a677021406492b901624ce61f985d124591bbe3b286ee8e9b030404d86e10e9a10741d5533788d64cd60708106a66716742095331880e16a2997c293043e0c7a996c3c5070204149858392a65704ec08853298e2e1d5a993c13703ea0be2992c02b018a1b12991c547095a0ef2990c5a708294c7e0a080cb21854c7631b8536a6371d94383472388d615ae1c0839284fb1b4c391827c8ac700fc01781a30ac6073438d870f0d8a15ac0d952e7a5ce1c3a372c3930e861b9298bd3170afd4c6603d931780ee138a92ac07724a94c560a0819ea6270f7c1df531182864c24987c075033d4c362ce8414a6171d0c37d53098286138a983c93121ef1d141bb4563805e158c2ad90f6a60b051417d53038dfa1f52980c07b00e6113297fc0ef22094bf606b828325f701dc0cf52f981a244b297bc47f09c941ce2d69072a5eb0f2c36a52f381b611347f8c07b0505082e2d68627066619ea103c3d50bb2093c1288207041603047f852f18b4e08da977c6330d25100620085a88903079c017803d02521b5a23ac4750902185a976c42d01694bae07a808706220572974c29105f14b9e38d81cca5cb14ac1d252e381ea185a970c0e102094b7e0d381c6858707f4011904705864b7629481c683e307c40e852db8a56160296cc48302214b5e081800301354b562578120a5a7151c2be52d181d20442967c0e302c20412966c42909720ee2965c5270b014b260498156a58f01fc05492c581361b7c37452c3820649b408c52c188fe044295fc44d257b01c427152bb8a4e12041d252b9810a032405945ed8bda17cc95bd06b1fe73fcc18152b583f2071a839d0730cf14ace1fc926aa5630a1c17182a4a55f1bac3808118a18700e486152ad88da1dc43ef52ab8ee61982954c6290c56187459e52a788ae114461a52a58c82131c25052a38c72429424a52a18b0641aa94fc6d90fb94a7614587f28f4f1e9c29145f18be20c0a94dc13d056e0bf294cc08301513dae1e983cd1ed54a5e09e82cca52b01e403d82faa51701cc945529380e64a4603882fca51f04dc17d528da2f219f2945c07105f54a2603c82faa0330f6480c52878ee6200a942c1a303613efe7df8f9906de3dd2941d0b11ffe1422940c21524f6402293fc13f022949f610a831ca4f7180418f5279a0c219fa93bc295063d49d6830867ca4e7130c080927188a211ba82cd05904dd49be09a8122816f032c05b526d8de61bfa935c5c90b5149a60438156a4cf02340ab52658b8641aa931c62d05c60a1c930c101054d497e0f486d6a4bb0d6c10d90970c120c8292dc61b0cf9496618d831d0c12167c358525785120c94182525580e20a0a929c21b064149460808470a49b1b5c926524f8b862bda8f1c35b23c549363c384d0a4971e742834c25a49630942658c7ca497131c2618c52a49344fc18c52478bde163427352458c72185a921c1af0a4949062e48655076e154291fc3eb0b0148f614387d2a477165c1855239865a1f5a91bc6250cf948d6319868ca3cb479434652338b120c22918c5890cf548be108826ea45b08442d4522b88a613a2914c1c50599489e146913f20894896199900ca4470bac33152218622185a90fc3351e05457e31b915ea43b19e4830869aa43708f42078536a3e70cbc0a791f2a43344fc18f52178b22139a580c5c31601485630d8678a313189c8c452138c4e3fa43d0521182660472907c1c50a6141ee83d9128a0b719340e5912920b60b72906c5110c9a1f4a905c28d06354826110831ca40f15642a94ffd8c6a3ff2902c3372407189c33e52018ee6198a8ffd06321ca0c628fec61b0c4a314a8fdc6d90fdd128e25182d10cc547e62d3823aa3ef115c2298c24a3eb0a2c18251f39ff20c128f8c139024547be0688412a3db47b45bb832b17ad47b619b832f163547ae39585f6a3d30fcc27f51e783ea075a8f2c5f90c021ac42cf8318a3c7173c10d87daa1071a9c35190832065478603a819ca3bf116424951dda0aa13aa8edc639059147660a082faa3af0e7424751d5866a19fa8e9c28d059147461878158a39f04d408e51cd8de61b428e5c1c50a6d472603884e4a38f17442d451c58ee61cea8e1c64709861a6c7ff8506a3830a3430b51bf8c4a130c33e87f10a0d43c633b86bc889343c422451b38c7a46ca8dec80123771b2433c51b98b5e188c33c51b7811e02e28dac215208913be22984eea367186c833cfe909ce161c2c690670cf146b631687d289df18942778fe909ce20048d651b1898e141a8d7cc0f09ce46b62c68696a3570e9c25051a98ab20e9c2a851a78f2613a28d2cf91093e3a228d1c4c10cbd4686830867aa33f0e141dc519d8cf6) (ReplayFast.packedGroup 6 0x387471681d5004642ec71990111c320ec425e8635264e389c2468e3707be15f2246c63511de1974717889d091a0a8470350bb82724b52716c03f1c3a404470c80411c6201ec03b8e2d1c6612bc1de8025024138b601f8e1d03ea389c0fb8e3700ee0ec432e889d0542381c494c0e7021d0ec60208e31097224741d884bd0c7200fc70e80411c62346468b8e2c923b04d470b480b897a11940208e310096013c24d84af09a238ca1d8c3b1008238c41ee83d900f212f431c849508b2117409043b180f212f431c80411c62346468b80e70762389c156880a876312f40208e3107ba01ec03c80750c720ec247fc1f7217523be32e85211251239e1c283a4897b010471884b9097914b63aa8786897b00fc70e80411c62410471b90ff1c6612f403c807b07b2048471780e71c0e11ac477865d05f6389a25ed0ff1c660104718803f1c3a410471b84bd024204dc713865d11de23fc261891c897b12f401280e71c0e14b431b83a51c5e11ac47788e70cba148471382bd1c3114b625e803f1c3a4c9c713865d11de227423582a11c5e386429683a4a1ff0104718813907ba138244bc2a10a42225a25ec03f1c3a01047188d191a2e12f409c84af07ba38b60908025267a153c1de43b1807e38740208e311a32345c1d881d5004606ac405c4b502410ec6719803f1c3a010471880451a32345c2a5854f1c6e4cf432e812110160ec403e44bd9c2e04d4719803f1c3a010471880451a32345c9d5854b0a9e38dc99e8121023a0ec40bc8e2d097a4764713836f0cba388c40590fea75700fc70e80411c62346468b93ab004a008c07881d5096a01ec1de53ab826a00fc70e80411c62346468b8121023a12d40bc81ab1c5a075425ec1f303ea388c1b78e26896b12d425e8616a05301e403b9028a75307d40ea53a781ce04cc09053a5826604dc70382a11c4d45263189148a74707cc1008554a54b115c95253a18526087c18c518d8aae46342a8539f8a6e07f4297539d873e14da9cdc13f20594d5630e9354a733034c06d8412a3df03648f7539781a210527ffc4cb0c7a3ffc283539581ae44b29c9c45709d948061a68ff705d64804401539182820bf21d9c3b313094e3e0c58502a717146432a9244a70f12542078492a6cf0cec91a524588b249129a9d1a10d2d466622b9146a0cf115c32390668fc314443f051478cf2415483c49838f1641e2390c721228d0ece9b6897d26ce25ec22b83b3131216b44c1919893171b24105498392fa4d4c4c583ed07de25dc2e689830c0a40ca9c2c641098e19e49bcd1790cbd260e9a9898b12fa0fbc4bb85cd076626244c3936712f619042d6845726da25fc26386790fea1df43b992a50cbe0e9c2ac85610aa2260a1d9c3b3130e0cf466389810b5615a4348868d270a18cc4b943b3867a0ecc4c35367a6a6262c782c4f912ad3bbe01181d08ac707a42b14ee59dca3c141b78eee8f471e8c3f7535b8ad2197a9a9c649130e16d434b88010d924d6c4c488030ee61a5435d833d198e26042b4863d12fe4db432f84cb12f24bc62788936a063146481852ada1b620248354ffb8c6a3fea8a9d3530a49148e9a9865e87674db435d85230d064ab44b99379076606bc0e289810b5614943d4936687674ab44b993790a4625fc338936d270e26042d592f1087e11044bb83f309e225e44be84cb08a60ecc209839122a50ece1f9937926da204440980a301424e2c1d383b3130618fc2d990e98cbe460c29e43b38b9a146432883b30b524e34874538b8b9a4e2a978d387130216ac956897326f2148c338881110264d9c3dd85db0bc616c42d985b704ea260c4bb92f1046e08fc28c86510426085c20680a3271a00a41d9938b887a13ec0585387a55a25cc9bc852323964e3c9b393870f76160c9c585e0a71f14c48e583e50a2e25fc3388811102611044bb85cd07e60e7c20785a9047e084c10b9035005219449c6c291208e0b329c3d2ad12e64de4291938d26cd4de62ac856926f14ab6291938713024ab42ac85610a5e14c44c181af0b8e0e444bf936d09e2100c4bc897d20c6132c229897508da0c943bc872b22314ab6177852312fe4db49b392ad0b0e13c44bc897d0996114c333918b0fbd4ab69c3898105de148c3dd92ad035e4e3c2ed85b712ee13ec4ab538f85de25fc9b6844112ee17341f984f120c625e44ba84cb064a199c88c87270fbd4ab64bf936d0a6e0e44278897912fa132c22992ad0ccd4e363dd85e3271709d49c4c40f047d4e1e29185690b564e129b3c97f26da4d9a9c2c50f05de25fc9b684f112f225f4265866d08a6199c3f287df0fba1ea43b8852508de0a6c32186d88a4725fc9b68693126e4bbc317897912e6260426582ef0ad216ac33387e50fce1ea43dd86cb0a4614941c881af270a09d42ee85e30b6e10fc8628976a70b0e444bf92f1082210fc2865383a0d6163c18144678e521dcc3e982a708ce198a9c0c66126ff1dcc3e4511985de44629bec6550aa14dee2b485dca6f3483c4c043018b260c043e846db8db61ea4292537785de0a243e887df0cc147ae958828723d54dbe14386d8a6db4dbc9b65375a0f21e4c3fc867ea6e74154274536f930e1864310897326de0cfc3495371a21e0dd29b7c61f09e225e29b6c9890c36261a9b5c55922a14d9e3f2936712f64da632084c724454d9e32982eb0c86))) (q (q (ReplayFast.packedGroup 6 0x184c28b851d274a08f497d81f90592071a97dc5170a3612241d2807525f54e9669285fd0d26103c0c152fb80f2067c6a2836b1a8d4a262d1840f0475247609980e70221060e69985fd1a4a1a340c1891c9a4f4f6409d90490475060e30885fd092a168c35d81831a4e4f6411d41839a82351494485190a2e15dc6a98d491a82353c32e93c1264e351430885fd092a00d428e81f90462071c679810b02ca34d49dc81830506036c9ed41838b36168c97d804520ee0234139818306b6056297dcd3d1a8234c616b8d2a923b34cc2fe8d250d1a4f3c6938d4f1a92184c2fe891d058e0b240df82311a62361e06b8d5d8276067a698c5190a2e15dc28e8d411a8a354c679932702ca34d40748111026634ac16b81d51a79247628b851d123a349c6a08d45053e0a7468d8d3b27aa071a693c59b0b464bf40cc86bb04fe0d7c9dc817f04e524766988d27123a4bea693cd312792145c28e81c71a4d34c628c85170aee35046c38d529a4f146428b85771aba361c6a98d2708d634c49d64d878a2e146432e93c49adf4f0c5b74d5d8a2e347c6c9846b1b0e2cda698c65d2749348e6b782d71a6134766ae8d23053a34726aec29f054235729edc5a11a82353c6a48d530cba4f041188412a78335146a086130a2e17f469d82c7053a4f029e7cd331a4a168c11d93cf275e4f6609d93d781a2067a9eac077037e04529e7c5a31a4a08dc69985fd0c26145c28e82c9038e01cc03b819f275f35046a2928986e234fa699cd330a32145c10192890af94a5e17a929705f543d60d190f49a6734942d18e2d1a65027e6a28d5319e6346c6a68d3d1a9e00ac0b380c5013e00fc0f1812f22114b5e37992d69c5b05040cf80d701a208ea699c5fd1a4a1a4c2d18d331c5a08dc11e81ff275e04f417d53af8c2617f416682fd028a04dc20786110bfa125430284bf0c260b346a28d1b1a9634ec69593af1a9e127c1518b309c5b17f469286931c620aec716840d279d38b671882bb1a4a38b411893cf9a8a354c68d8cf302ce4c9a716c1fb1a6617f4692868d0a3214740ea85191a8a354c6a68d4b1a7a34fc29d85d903361aa41b68d469a6717f469286930b4638b469993cf27a708dc9e8c2bb1c614f3e69285fd0d2638b46999039827a3c6e0ff82fa9c5b01242d185190a360f6c1de840d047a08ec01b81fb01b638cc716807c9acf021405a4d338a32146c6999295077534ce69285a30a321474699903903a934ce6928d671a6535f69bf85dc9acf184c2fe8d451aa6346c993816719e608c416682f49a6710e46b88d671e36353c6a98d1b1a9a34fc69e8d03025e00b406385d9007e34ca6b3cd671afa077c6b74d6783da078c6b34d7187ba35c29e6d3271b8d4f2e03c93caa64f145c28c9326a79701ec17e491d80d224729e4c13b02294f1e623855b189d133e08c910d099d35a629d8d68a77703a40895327a64e4eec504c5610ad228229e2cb6f16d64f0e2ad8b74a78314845b54929826624a29d2c5170a324e9448e819f00f201dc2be82eb1b2538c628b851d1c614ef605a8363032538b609b8d918c0a184428c851b097e10a41dd4d259a4a0cfc28b8519277a38b49d2891d225a067c03c80770afa36443438dbe9b2337046dc865d1b2136fe6e38dbf0cba365a9ded3bd1aa94efe1f5857ca77b1a1c6a853bb8a2e1464509855d14154ee628c851d03a94ede28b85190aed4ed635486baa7670c242cb84eca76307f411c53af9a9211ac6a753ab88ae13a2867c5170a3611ec1d250298a7617645094d718a32146c25383bc9a67091c13e4815902a205c03e48139022204c03e4d259a4a1a1c19f85190a3a355471693a5123a365c0cf8077026a34cc0ea82d71ae1381e1718b549abf00d47034d258bfa0cfc30885170a32147428d85771aa238b49d2891d2052067c03c80770276071c24983a51a4a2dbc5b590cf16e9349628c85170aee4eac9938d251abd4eb628c85170aee314c6238b3d189e156c9d54d259a4a145c08082a11b0e311a9d5cd611a4e0a846c953a580d201ac0cf53278a2e146496aca0d1432156c50a52bf89f613e41f392bea41f04f408a50ff80be1d0c1cc50bb8a2e14644ce899b0ab626626c3cd590a42361a814c91d225938b6716814100d2067a719c14500fa07fc0fd82389c6307ec0e34e2f9a8234ec1508d1a9c5b247498a4e1984060bca703c0e9010e41da68bc5170a3201e403b857a923b01cc06b80d10fd523fe039819e91df11fc93f489d8f2a436c182480b87de13aa3c3c0db08991d8631786928a9f443c1bc44bd8b6a18f4835448d8c6e483a1d8c3df11fd013601e804d1c15013e1e4838108d60ebc268875f0f0d013668b8d19007e38740208e3111de153c246933d009a42ec719404d897a147c1d8803f1c3a4c9c7138d171a32010471888ef0a9e123499e854b1c6e14e4027804d0cba15d43b087871016247409044bd876200fc70e93271c4e345c68c80411c6223bc2a7848d267a152c71b82cf1c3212f4719865d113a4e94150810f1c0d225e0d58296897b00fc70e8d171a32010471888ef0a9e123499e90ba891b0104718803f1c3a23bc2a58e370a9e0ec425e8d191a2e180431a9327059e389c70c848d1c6611d42428e2f112e381a477c03f1c3a01047188d191a2e38b40ea8023035623bc25a9029024123be0208e31007e) (ReplayFast.packedGroup 6 0x11ac093803d005a013c05d90fea5234a44007931aa75b071481fcd791aee0b947ad92d31eb20f7c7268127007a045c016804f0046071c14c8291266e1bdc36b93ad207e152c89b53ad801e02ec98dd02102823b82951c01d002e003c01192a2a5a70f7c00e8017001e008c01292e50a5642940e382910c724b4c30b42e59c9a049c01e802d009e037c00e8017001e008c01287ff05ca3d7c8ed8f5925ca14ac23290a5038e0a6431c810709264e1c37b84091bce1b5c974c0c51eb9476e09380df00460e04235912b266e0a640e3851f072e15ac3a7512b81be1bc42b5c6fd27490b963ff8e4d07d60b947ac856b0b02147c1c08127007a00b4027805f0e860e523ffc3c9078a3d7c1728f588ad7005c00780bb00fa15260a18ee085e34c6c1d742e587d6008c01292e50a56071c148912b0ffd0b3e14c810685870f949d68f58809f0b3c74194071ea607bc7b1804f07be0fac1f28f5b1ebe3d641618e4d05ca15aa161d4071ea607bc7b181e71e56078479c81db004635dc6bc82c2809f501c7a981ef1ec6079c79581e11e72076c0118d771af2013c161c5490585013ea038f5303c23ce40ed802303aa0094a038f5303ce3cac0f78f6323b64b947ac8e4d03c23ce41678e8300b214e42a58f5b25d23d7c2b5849f05e2013a974c025280e3d4c0f38f2b03de3d8c8ed92e51eb2078479c854b1eb60e0429c84db059e3a0c02e805901be126c1d787650e0e046296ec143279d476ea0392dd0522476a96ec017001e008c00e90a5280e3d4c0f78f6303ce3cac0f08f3903b6071c96e852b092a0754a038f5303ce3cac0f78f630a563d6428f846503c23ce402e85390a963d6c1c083970e9e1d6c1d7849b26123b82895c3e5004a35e40a29401257644ac97482cd27165046295857ca81f14e40ea540d9e7215262a481d48ad7016499b846b0dee1d542b5540b82e24ceaa04c54b03a9501e0ed91d91dc115ae02e856aa80b05840c1540387ca0e92a00c14527ff0fac27153fd8a5e071a9fdc161081e379a167c2cf27f543f600b800f07c243f22a2c49b02f6048a167c2cf0a5304d477042cf83de3d8c0ed802303c23ce40ea854b1eb600940f38f2b1aee35e42a4933d059e18e49728f5907020a6429c81d101ce1514726805d00b2037c2948f5f08d6041c378875b075e126c091818f031a48ba294c1e71e5607bc7b18d771af2076c01181e11e7207542a4933d0a5248fa9fdcf53026e076c17d53f981e6008c99e82ab25b94fde0ea8f38a7eb031404d53f3840601f29f8c14301960672436c07f017a02a2435c86d10d601f29f7c3e709c54fb607492c0a5eb010497a53eb801e005c03e41a7834e0a5a9f4c00d002a01f29f3d04702210aae15e82ab0c2d4bfe0c292fea5af1b7c96b53e5a52644b29f1c3e70852129c1dc518780820e048c3408b81ee0572044c089011616a2972c3e525c94f8612580a6a7bf107405453dd848e029a32dc02d0cb54f6e016812f07a6196a9ecc177267545ee1c0853b0759061e0c3917aa5b303a496c53d580fe02729e7c03301a201f29e2c3c507020eac1c993c38ea21d729e0c325068e1f5a9dcc61b0cf543ae324834d05c643ac8354263867e4bba12bc25704c616a29d6c3c30e9e1c8a9d2c49f02314ca607182a10205439e03890e6a5b70f9496d42cf8a520b3a97dc1a30e2e06c292fc02f025600f41eb925ea26b10d489a52f7877e0f0403a802101694b0609f92c0a56b10e41dc528982864784984520d83ba068c0da509d840607ec2984e2d8872455a6c5c07100ea13826c4c08f04ae02d26b9c3d90872467a64dc0db193535a612d81d3003e02d26acc031079e1b5a6a4c083014d34ce15f848b241d349e319862f038d34960469076989f168c627498388a6260a68fc04300c209cc1414d1d9a3a35646c182a31a3d33b67168d270591313e11e8c7904752da62ec8d4c96cf15846224b518f761e4259bc5170a322d9c5b5856116d1196e36b86f702090e0e06480850161096698186c4837300dc019823c8307020404d409f8a2e146412c93cf213a34cc2fe8d25013e1a4c9e785a30c2609643ec82c918f208f4069912d1a82346c7178d3b0a36145c0c18d4919da14646a98c4f27820f440a4865b0a4213c45b38b3716a206e42728469070604e42768d2b0f1e0b449064c798a2e147495a4c4f8c2617f41648d411a8a354c69a8d1b02c60a7c85d47d9827e4bda12cc09f07ce0f741f583c300f6146c28b85fd1a4a1a4c0c18d330b42184c28e841304b20b240e38b6f1a92352c7178d3b0702354c0dcc7d90a4206e4994839496df01e498742598a36145c2fe8d250d26027c0c185a107ce104c34684f109b60f741f5807b00f201d469986130a32147447782c7046209646a08d731b16364c6c481970bb213e40cd81d51ad1096628c851d276a07540cf8d4705a634f20c1c3e32181027e69985fd1a4a1a4c30286110a2e146428e851b03064a24860807500f201ec1e183e107ca0f6497d825916de103c0cf8d411a9e354c69e8d4b013e197429d891d189e32d425f84c318f12dbe28d851721820f641f2807b00f201d430985190a3a17f4244819f059235046a78d531a7a352c0e38d1d0cba14ec5b752fb8a36145c2fe8d250d26060c860807900ea34cc97d819f1a814bee69285fd0d2634cc0c192890b46)) (q (ReplayFast.packedGroup 6 0x354016804f00461b5c36886f70ea24cdc15ec3990532147c29081c71e5506366bb8d79018a03046f38e1f02fe4cea055cee10156126c741803d000a3d8c0048f5f07ae0354726802d009e037c00b800f02321c0c38386d70f1202ec03e81411ea61974268846b1eb23d849fd82f881e70ee421492b51eba030470f40ab804a0ef41dc841b1d0600f40028f6300123d7c1eb80d51c9a00b4027802308524ad47ae8e1f01821b14373929901563a9c12081d11e720b6c7ab8feb1ec9002677080d5000a3d8c726802d009e005c007814305ca3d741ea80091d0600f40798f5b031a0af49e7807d1bce02ec06593251c3e1b9c20e929905f3434c75342bd828647820c6c17502fe3a9c70f80c10106107497a86eb015103ce1ee8143222500260a18009057a3d6a004c0051ec60b947ae80d500123932078c6e10135002602080ef1d4e0f54016804f0012379c0b08081018a44249fa400981de3a9c016804f003a35dc6bc80d100124f6470f80c125ea1bac94c40d5800a3d8c7268023024a016c093812f025a3b847418f5f1ea603bc0798ea701aa379c0b0808101e23d6415e8f5b070206347ae82e587ce40fa15ec3dd0f0503c607880251aee35e41f182bd267a11d41d2863705f10af625884e2831b35dc6bc93f50dc21d4c1ca83930a3e14842328f2b038e0aac25884da81ab39340938e8301e204b47a9812f1ebe3b8402d8125000a3d8c00e8017004603449e783dd07c60f9c7ad8f591eba0e0400480d50eba1d441ca851f0a423cac0e382bd045633b206ac38122f60eb4a078f388013106c20e8e1f031a02ca002ce4d002e0014004812f1dc212b47af4009800a002406a8f5e8587119427240d5802e12b47704009800a49ac0048e4d01be003c3ff81050dee1d5406a856b1eb20f3c39183991eb6147c81083b11dc203f609a8141226d035602780df017603549ed8f5c800b3934004926b1bce03f400282c31ebe04bc2a480df020a1bdc02785470a4e4fac7af812f018a02f47708f5d05ca387a2a4c04f01be0f0c1f492e90cb5151e06f812f020a1bdc935804f0176149e6ac92cb1eb10b0e935804f01be005c007802507d64aec7ac85271d06049c2a4807d01760b0c32d452787d649ac02780df002e003c09c807d0176149c32d83c50f063d6a293c0ef1d4e020400783eb002e04e403e805b025a3b847a9903f019650047ae8e1f093612bc7ad83810e9900167268d771af20014093812f025a3a0c7af8f5325224cf2002cde701fa002472680df002e003c08280050176031405e8ee11eba387c1f4903f00fa3d7c172c1350a4e0b947ad4527a2563a0a172c01d085a05fc05940059bce03f40048e4d05ca001479542c3879a3d7481f8ee0800b49ac06f804f0cb60f0c08286f70e2a1b8c00b800f004a35dc6bc809b000a020403f8ea71c3e03bc07b80f51d06185c1618f5f26463d6c1e38f5d019e01f40a28f53054206d428f85808587037c027865b0786041401293db22563d747ad842d0a8e0eea07ed26b0012393402780fd1ebe04bc2358f591ec210247ae80c507a6377207ec46507d64b4c770400985ca3cac726800908ca03f40808ee12186379c0b08ea71ec203bc07b80f51d060b0c2938f5f25a7050c2724527858600f4232802d009e008c0128d771af211ac7ac8409074a3d7428f8527018a0f4c30b86d10e224834a0650c3802e12b47af87ff88d63d642b5c40f1ec112b61f592dc8363126c26d40099dc239342b587ff1d06049c1728f2b005a013c6bb8d7900123a9c07b80f51ec206c49f580bb01b23d748618f5f09ca138c23e847b0c2e3d6425683cd230e3d6a861c0d91eba02ec093803d005a013c06f83d30dae1bdc0838f6b85320a849c88f5283633934172856b0ffe3a0c0938f2b009e037c011814302823d7c7a982a1020e1bdc38a92851e7244aca048f5a80131ffc7418127009e005c0b08de71ec24f3c20693fb028605047ae8f591ebe3d4c7b582a1266e1bdc38a8755036200241c947ff802e03bc75381611dc2379c09a93ce8ad70f0c1ef83e907d60f947ad8f5d1ebe3d6409782c31d061ffc77042c387d63d7c09783df1eb6037c2b582c28fff00b40278d771af203bc75381611bce4f649d68e1e85cb3934016804f002e35dc6bc82e51d0603bc75387ff1dc204d4969931b218605846f38f61279e4f6420693fb07be387c7ae8f591eb64eb60609186a63704d4012846525ca3d642358f5f25db0fac27250c39c9a0b9474192d324d63b8409a87ff009e037c00790c30cb63d6405d9021265a3d6a969cd771af204bc0968f5f1ea64fe4948c4b1280149ae011926aa1870b947418ee1026a1ffc726804f01be005c6bb8d7925a6430c7ad80bb0082196a935c041007e3d6ca048f388fff0b947418d771af20f0c3ff8f5b25a63d641e78f5f02721e0e25784e285cb00946bb8d7905ca3d6c9698f590f060f3c1e68f5f27c63d7281fc14301b24faa3c1c2e51eb60f7c7268127007a00b402780170f0640fc03880bb0daa1b8477093cf0196379c9ea8e1ea07f003c2a490208f0735e46bb82e51eb64b4c7ac8e4d1ebe40fc28f93ad25223d4c98d851f08d60f7c093803d005a013c00e80251aee35e41cc87510e861e0c36886fb266e4bb4115926b09360b9c26852ed9bce08ec06280bd04223d749768e1ea637) (q (ReplayFast.packedGroup 6 0x20c9ee5211830206622cac0e724210c062ca8300a5b30fac98b45ed8b1617b288dc5c722354b362da90b0a59704b4994400581820012963c0c301394af606093dea57704ac9d252b581824f52956c175032d35a60668d68a54702f4963529184064c7a391c3c90e454a160959336a2eb18fc8ba4f5783fa3d5a295c1fd0a5510ae1ef842aa5030cec977439987ee0e62935c10b254547fe09f92d8a3c307f496d51db83ee50228e5c1dd250947062d593549c5b062471647e18b7a1f828dec33d25011f5609387d48f8719bc3e147b7806a1eda4bac3b312e9467e09d92d0809b00ec02648e787b2239a6b3c0c91acd433e1f190cea2af18dc8e5514387b2467a212c3db0849413e0d2904ea09b0f64826511b8ca24632861c32504f2430a884c33304f2446c1054f53a37a42c247fc29111fd17568d090b08383238c4708c3d0b5616b461c8c410c5e274c88485d51726085419e9143187e451459a833105de486c0e08f53047645ec92a82fd22ad45ee10a85cf06b647fa8abd2fd1dd53d4e61e85ab187216b4620862f221217545c98215067a486c0e09143187e451459a82ef13a60cc433885170462103c998852f0b8e173c2bf8ad9279609e47a95145838a472c207823ca28730f42d58c390b5a310431785d5172644de35d90088bab30f42d58c3913a630ac0a783270b0e16241a283070e761cfc49887730f261d1427685e90bde175461f8b35091a1564895c2eb0cc1175661e8c3f05de0dd42ea8660a233188488c5109987a16ac61c85ad18821d8419e8b93068a30f42d68c4104c62cd42d58c392212310c61f862105de1d8419e8b9305120c8c31786710a2e1624181873b12621ca43a2911906ea06bc13a82790a6e2b642e78211245a101411c5109987a16b462085ab1872461487ec6950d75430e1a39371278140fe86d87fb0cf940860a784ea9fd70cfc91a4f6b8b0e13aa7b1c349029e4ab41834f618b06162495b415b83fe056a296c12b0702127c1cb852d09a13d763e8872f05b90afe09e8115057e4f9a7adc531074914d631a85349eb30f9c2704f5787ca5042001c031008204ac36a8d590dd61c0c05380032749155632a85548dab00f409586d49b13033405a8d8922893ce606784310312455a795c5d108793a9e0ff925505f514ae29581c69d0704c436a4e4d9ff6160270fc0d9033d379e36f809a9af3464c2bb4d7781b244b2676c13f09c9326e1008c9a8127025404985a88857150c21583ba91ff0a3c01447ff840216020f8c1a503e11e0e33a91c08edb173c1af86b08ecb0ccc177912722f245d23aac28f05220fe23a6d0710bbd1c1e13c85dc8ad7462414391fa8a9304ec0ca427180ea4af2134c2710b3e09a22a3ca4f0a5313ec5c24527901242c2256c51b0a2e0e92223c0cb22ad0ec630d93528733028417cc217012d0b9609392e0857b409c8cf418d82224e2c08740fd8972047a07bc4ab09c503b607b92e2813701fc04d400180023b8206acffb0aed000600080ab80ee23fa04dc0bd0135013e11585a880030004770400987ba01f2002c08327bd000600080ed01d6005c0128d771af204ec0028f5d00124fac9e78de7009e0f541e683d3078e3d8c7ac8f5f1eb64aec9918616809f03a475380e71d06032c70f8081005602ec01e804f01563d6c9ef86eb1ec21b5409587d91ebd02ae0748ea701ce3a0c015803d009e037c01280ab1ebe04ac36286e70dfa4a6408c841b09360ee2055c7d91ec1002603a8d5d00010016000813b01ce3a0c06f8017001e008c17280d921fa3d7c03e8f5902560f0c1f483db1ec63d6c24f8381274a1c0c3af818c800302ac770813500123d7c726800108d63d64002804100763d6c70f83d901964faa002ce4d015603bc75380091ebe00042358f591ec24fec06a80051ec60f5c02780fd005a1b4436f840f0306379a000cee101fa02ac0778ea7000a3d8c0048f5f07ae0354726802d009e037c0118d771af200040b08de71ec24f642078e1f1eb200ec36b86d10dee1d4415e8106800302ac770813501fa00147b180091ebe0f5c06a8e4d009e037c00b800f0cb60414020803b00021bdc7ad8e1f0eaa032c03e83d907263d62179c3db259903f605d80ab002e003c07e852900f903f603c80fc831b06341d740fd815602ec77080f382f6065a055c0051ec600247af83d701aa393402780df004a3a0c01e80ab01fa3d64235865b05e6126c24f8f5b01e60f6c7ae80c501823b846f38e1f04cb10e40bf92b881fb02ac74180051ec600247af83d701aa393413280fd1dc10bce08293030de1099601e802d009e037c012849b093e3d6c1ec83b901e6106c21486d50cb63d743b684c3088d03f607e856b1bcd09663b2805e81fb008c0028f631d0600247af80d51c9a03f40e88259018a02f47ae8e1f21fa09940a08f5705aa3d4a12cc03d07ae00b4027825881fb02ac741803d000a3d8c0048f5f07ae0354726802d009e037c89b80fd21fa0bcc7ae8299018a450a0c6c5390a764fda055ce8300123d7c0558f5b093e3b8417c818d1eb10be60048f5f000a3d8c1eb80d51c9a476c8958f2b1ed64cda0c6c18d1eba10247b0418d800a3d8c0048f5f01aa393401e83d7009e3d842078de726064c92055ce8301560f6c1ec8f5d1eb20be40c68ee085f300247af8e4d08d600f40028f6307ae) (ReplayFast.packedGroup 6 0x3d7697683eb28b12bd6a53912a8cb30bac2ac85690ac2196457a8b5b19520a1c13c834b0b72171c2a981c91eba164c39954a9a6de1f728b4c35b22d1528e17594a30cce529e3f287dd0f76529ca54936f8c864dbaa54c50f0b0a507c57a54a795722d6ca52c5ab283d528e2ac85690ac22bd45ad8ca90c86488c1a585c70fba154c3969438a94319bc1458643253e488aa4fc5c70aa1527604f922ca83f09e4a0f549b8cce1f943ef87bb211217742c384e68f57187c2b485ab2936199c17082c70f560b22a4dc7e50fbe1ea43b8852508de06bc07d82cc9f9f3e9c3438fcea92f09e4a4b549985de430a13dcf1709b503fe192827b01fd441e265861f0c860bac33191070fcd525e2dc85dea92b00e401b85368f5703ec0d7846f0f5614929f1c35b27c5524e30f93cb8c86198a87cc61f0eb21dcc33386630ab217bc87c852ea447190c9115177a79645daa48c2790b721f1251fca41144a504451f548f84f216e46be548d80c200a2a41c4c51fde4c76a41846c88e3071498e847124514a7619483452539522e39587faa90f1564a435489a0aa46e249ac3290cd20d14145864f126917ce49885f28fe70a2c31287f2a90f123450845f38b2617cc18147f388a21fcaa42c1611bc5520e2ac83910a5d520610d8359063951fe14694088b8b17142cc547d85c649823f9c64f0fe551ee49890b308a6053ca325479808e01242ab54778b4e08e2a3ac2eb068a0dda94ec643253951ce5a98c6105de3ac2a38c643050e119a29fc5b30ac218fc29f546f843206b25c3cb0f091a2e1aa36c5ad268151ae1b78f08a8d3158431f8660a8cf1fbc859922a8e0f15843835461a892093a266d047022511560a7820e860f03ec23743018b1a13b2107c34704120c1a106c2ef28c1052e1a291f480170c9c30f82eb0c860a2c1a283750e921d1c39887730e720b7c3318eb121aa47d4266820d041e052c180811908aa002c3814fef8c3e3fbaa32c4ed28c7165c1834eb18c3e3ac29d9d3b30e4951861449260a2330c9488c545f810e05729d9d0b312624eca238c39101f611c27f7c6411fdd5176076815ca8b701e4a2cc0770b01515e2d585690bb551568e087a58f4a176aa29d1f528aa1cec27685910fa5413e8278236a7f7154c9fd85569ef70c947bd40ff8e7603fc86a4d7d8b5615a46be9316a40f1c7c3dd824f0bba07249035371841209e49b88302a74b156424651eb851e4e922b1c5c70ca2154a13dc345064a514c1ba827b21860a2430f856281ff0d14192945306ea09eca2b864321860a24337861f0b260c042fb91eb0e5e1f7c39580fea8af430c19282890c3e0d14a2991f506ea1cec13d85638e521cc43b9911901ff0a9c07f8562a8ab19bc3c787950fa6436c2c9830aa8a7190c192828905de19bc3a4874708ce1ce42c990d488cf187c23345638c8644ac2b19114a8a30c9c4fd544f88a650ba9d2c21327494c1e98391f4a89b00dc019823ea853143c337828b2851512e2e38552a89307242a954478ee644aaa22c3f308294dee2d5937aa45318dc914544387da13b2a20cd851eb948f6321923ca87f0d2c1bc543d82ce3bfaa1dcaa704f228caa1cc1c9222950de09e92d0a86b0cc45225433842a0a3419c831ea8630ce48da542f87de13b2a08c1cb28213aa617582e316f53346668855d19b5393e2b48cde9bd3393c75481611bd150b620285a8a4a70d6c929542b852a044c17a8e52a6b316ac9ac54298c864a7c9d65427863e062c18c542186625082a12c59d0821508e1f183a4a8430404729541f8b721772393c7df0e4e0a9a842c021210950761ac93e29d63190426286629caf15640d785309bdf395c75881611bdd506e17582e316f9506602483b5005133362b08ccca82f03b40ab50cb9f2e395c2358f8a88c7114c276438d871a118a135c26b219609caa0ad0e5008e43b29cfd39f0afe14baa09c34b1465504631f85b30ac214fc8c186609eb700947ad4fed8a623fb429b540f845e14c429b83e52069503617d82caa813086c1ac8320a80f41d422b918b1001471630e93ad238a47d2921c5690c3a16ac99b84bd04ea20149218236a80302540ab53fb87be1602399c2dd049e1c7c39953f98392093a9fbc345069a2e7a9f1c21b20894f7e13c9336823f039c08f53dd8c464f649bf93aca7b315a438353cf835e4f3a9eac649181e24c4835858f21a94f3e2d786230a494eb62b4912a8e0f16e4383512b8c8644aa162c03700da00d403582fb05894a5e94b82c6a74b06ec0d65391a66e18f41b89360a7034c0c99753618ad24d5695584bca68f080c2c053378b6a16ac25e856926c13dee17183451ef54ca6171834b1ef5435e1948209224e435c86a53258aba44a2991c3290cf61fbc49883490c9243542c791a0a63f0f7c1dc50c984f2432298dc5bf0ab61c1a98bc62b0ad24b8a981c01f0046055a800c5c304f2400485852fba7021772868c21521a14bbe1ab92e3250e12f28d0d1a120d548e69a390d724714ba62ad912896cf15a45b352e385ce190c3304f63864e3d8a001c3c900054ace28c92b2a43319d490c52498cea49228b2c63522c93d4e2d68f528bab16b42ea4e4d84023932970c1e725f50af61ec82bca30f0f148c34d1f80ca347a900c63d240144fe33a913ea28b18dc8a2452d879214b2383c5ad0e0d0ec631e83b0a5b7))))) (q (q (q (ReplayFast.packedGroup 6 0x27f24d8c5ad0cf21fd43b989ad066a0bac9d6912b1f623e6c5dc855905720ad4298490b910e119433b84f300162ef4500833506723ec2443c329110e1fec366947491230bac17a800b0c3e19a46ca88910b5a242c22986790fea1dcc75889b1247a2d0a4d8c61f0b5a0bac17a8d95121619e43fa84530cd213e491e8a3a921719a41758b4f0c860a1c105833308ce1fd2448c66905d62d7c19994710fea221e30f867c910b0c941938996904f42ac1bb4779866a0ccc4cb4777842a0c82393c3130b511a9e104903f21a90836229929c81ff0fcc209400b8016209c07f86bd0c3e1194353872716a60bbc0808331282a2ed4542947304191c9e265861f0e4e2244447877712e652f458a47278996187c177810106621de42f785f50e4e198a3bbcab705d6242a353c6bd013e132c33991550d4e1ddc594933911091dde229861f020211bc3bb87e72445221630f8b29157617341f9834b244640cc3ee8b1b064e51ea353c4cb22aa114c35e809f0ce61de43539339110e22144b99429161d1de6265861f05de0404198846f0ef21d643bb86cd0f3a1f9ca0b850c8d4f132c35e846505ea1a9c1778101066245dc34394be8d4f45ec17584cb0d7a187c232917713621a1c35349b192162ac2353c4cb22aa19cc30f82150d4e0d7418e814929591a9e51a9031147d03fe35e861f0d4e26544fb8825104626c44be897313560bbc07f845112c613e44f049b185de208c412809f0ce652644d5833d042a523ca0889f313ea18bc3b0921b0b8e19440de9033210e4394076831e8d4f1af404f84cb0ce61a9c4d88985267245544e349b1933a132c30f89b113664f04a5d873a9363267417784530cda132c30f82f5069652a46c2835d12d51a9e35e809f0ce61c8435385cf267252744c783ed05de257427c89bd0f9645c475849738ce6173ca4e833d29811a9e39084530d7a027c265861f08ca0bd44b986a705de03fa353c66d0d7a027c4ba86a712ea0bbc33989a50b9a0fcca0894a90b5226c46c682130ca246341db84da8d4f0bbc33686bd0d4e0d2c6c294a88d4f027c353835d20660fcc4ae49738ce6263c4b982eb28220d2c91185cd07e609e42dc949b13361f942d485590ca2154c38f820527f1209e00586bd08ca209c4f88b4f0e560bbc0808331282a2eba413c00b0d7a11944138b5f14020bbc080833127662ef4a0ac33d042a50ac17a947c904f002c413917b1b1d4ece193814f08a6187c14493b3041945ee30f913d88a643e26c7c4532965209e005861f0d7a45ec26288270ce6027c6c794b7042a44f40dc85cf293a0d6ca0a9168a96f0bac17a84530cda2c5c39283311b0144f617582f50c3e119410a913d02020cc4a15947d9ca64eec18f513d842a06e44498ab928222d742e3903321ca1aa418c4827935a278c4cb8829104e19cc19e913d12fe173ca60949ca27b085419e809f0ca60bbc41488270ce6523ca0889fd13fe18bc3b085c7243640cc0de83f721ca44f28bdc6bd28fa45ea8bbd4b7252645dc98a8f1ea8fb1af4339846505ea0bac6c7947d0b9e0844a4e81b9298604041988e5324fe3df2a61c893162e530687291689b1f0bac17a84530cda1a1c19e8d8f0e4951f635e82eb05ea187c23294b70d0e51f40808331297f394c9e48eeaa8fb0bac4858ab8a2f7114c336861f08ca26b44cb82ef1052209c339809f067a085417a947d0a1e14446c689fd13fe1d848bd85c7232e4cc427292550475002e9e5800aa97b0c9ca29c2eb068a514c91154938d52064a8aad1551fb9514e3f486cd06ed50a60a794aca82f0df42ec8666a7c7114c265861f244652843ef918b8b22462a925c75924954f2e265861f2493488c840c7e70d96141a485d3cb069609e43f486cd06f51eae27d895a85b30cec9f1400b8d7a0b643d589f100163232483c9f100170c9c48589070ce60bac1a2828b00164dc413a809f067e098c8408aea8f57187c22987ab21f228023d5c4530d7a187c3d590f9864e053c3378643068a0a2ca294dd7812651723d5c827105250a44fe833f04c6455c0e29145081e0e7c1088217047e23fc92a8f1b22bd0b6635e82d90f562eba16cc6bd05b22ef43d5c33b21f10b6617582d888e3059c6eb42d98d7a11c4a57868705b21eac35e868721f146d69459314a27f50648c650f98c6619cc04f91b528661a8c353835d0a8f024ca0b42d98c660b642a350818b9e0844998823a9db30d74a1842d985b23b643a4877329253b661bb834328610b661469169051a114c336861f0c86488c3ef90890ee211bc07d8163059a474c27681fb03e20bec8ec8591028a04dc3e88ed905b239da3d5c4c5174613e452745478f561e3c7ee85468f57187c3b990f90cce15a45dc44718c6619cc30f8827105226b419d828d22d225fc23884c513c6194c9249219227e1a9c1ae930305d650444ff8519203642042d44471851a114c3d589fd0c3e488c3ef877108e152ee3b99222a97325ac27d89c6a96f3e5c779912d028601d4272472b8c3e27c45a7832705de083439587e91d62317c27c8a80a96b1e5486d814aa9670bac07f8996a9630cf47f3547da952265a392c61f162e26b49b7828706621c94a3e54af84c61af2a56d155245551ce39584f90fd251caa54d4a924451c8622087211fb952ae8b88fdca94f050c0ce54a5a6fe507aa2cc5692949) (ReplayFast.packedGroup 6 0x119487e84f509b63e6491a82f4a1fb3fac5ac4ff58d76002c9f18c99064e13ec4b14c998996187ca2947fd9fea1ff4a5e8c990c3243f43464c9990061dcc64c94d10015326664c88010e72200c3b9835322561564a60848d29b6537c4ea93ad13b1536e61693ad1861535e87e8feaa9830bac64c948f297a0bd487e8f7ea91f0c9c1928990a8a31aec66353d59856131c60f4c998ffa52f434a89078c62241a3fec7fd065253023fec8030ee60d4c17587fd1932202436694da9933283c30e94508ffb326417594d710061dcca5e848d0ffa1564193912b0c3e277264cc80306a6200439c8c9927aa537c507861d291d537e19394bea91f1dcc5079451a75a286a9eacffd29ad32669ea861d19320baca6b94bd28a21ff640486cd10021ce41a987fd291e0dd29eac80329ae1dcc8958559091a4f52a6ec49d099d4f56401877306a60bac40486cd29ba4eb450d832727a9537650794db864e0ddaa6cc21303a1535ea5e869505ea0baca6a86b51efd53561938325134148ee39c9089247514be31a852ea9a71bd417254d18c3e132c91147bf8c863124175861f0f7d533e22085dea3c71f7c3ee86c9181e478a8d1c63522a20e8c2ac91a3091d133e09584ce821b18e424784930742043291dd23b09d953360d2852aa5c7188497153b3851619bc22993b2a38347049ad83910982123a9adc61d26b551f6338947c821b043403e54cb8722125aa64c00b1879531e1758f888e3b174491741a383461c72a62c4c70a090b7e17582de8603436c404873f0f26115c180906aa983190ca6054c3a39a041aa60c61b29651f862b087e0a5cf068c97381b4a97f053c8fa51758ba209b238ec71d0e2e07348ba81b2a97b0c8c9eac35305d64f5487b54bb8996002aa5bc5c120d552ce1458eb186a63ac2a51c21104d9088e11185a8a93705946f2548f840a4d7613a935ca35344ec84391a90051520e10a823aa4eb187c93a4d8588a636129e7c275279e08daa3ec5d129394e260e2938922ad4df62e5937c9503053c54053838a2232e26c2d3830b0a162c6c28678a89715640e4944aa8ab15a4a2a45d58b6a1752a24c5c70ca25122933c18924cd51d62d68678a8e74c3420b83e10899401e14682cd01d2401a8fdc50f23f646e2a38c7f5240950ae02280430325506627284bea82f072c39d873105b95056229845118bd4fe62b0864320be1dcc29f82d30cc1485e3fa87ef0fa642cc90b4121826e04827a9c5b51ea54ece7fa85ed1006162c3e945238ad2148c8e053838cd21f443e988010fea478a9b3c5c30f9b1f343619074a44f18cc19d9226a69f16d483a52b7812605722f6c66d0d2e200c2f68800a54314642bb8dc6a4eb1144a41526586aa170c10492b6a4a3029413945c587de171290dc6b10b9a13fa90cc59f0475478e9508678a35350641cf838ea31b303c4989382a2f73fbc3c7514da29a3f72654c569195145de35e90e09fdf190426284510efa1dcc25091a91fdd35a60f98d688167032c05951719f5e3ecc32e8f7ea27b194c30b50f9807200d486550ab855e185a099c6ed014d047e099811e9ec31aec8de4d8f869e49926c6c65524311a3e35d868e96b7163c6c64a3f947e2c5c1998bc08bef07fc8ec4467866a0c9c5e0420d81a24c52005cf61041a002c30f8467064617dc1a68b5b06621aec6638a01272227f25adc00b041a3d8423385f7069a0c8c30f86bb16be331c9c88b5a95eb1a6c3618fdc910b221458b45f796ca0cc4503446788ce3d8419e820d05d60bd400590aa88cf3d8410682eb0c3e363c31e834d0bee119c5d7845315ea2ef2855c6bb1efd17de58b8b4f0516114c2fb47798ef22d8c1988a049fe313cc7cd420d841a002c7538f6185d6002c23286b709e63e6c94593151e4d3a9e35d9366920f1aec34645eda3161f4a106cd8f0bda08322fbc66b0bed083630f820d178226b419a8ea6841b18f430f8f6108a608344834f6185160d244f88c91064e3ac67b093229d4f19f43f78c0f21522ef26c7c00b1786281c8bd8c92841b187c1064d8d900241aa6c2d34f0fdd2ca619a867c95eb18f430f84bd26c24d544018bb90ab21d64317852f072249444d645ed8016164e35d8fea88cf0d2431e866b05de0a24192859308ce1cec2f645f78b2617dc3e990db0bdb200c9c145938b2617b255dc6871d392ac61a78ac4947f0ca41928b6293eb170c1a7833524ea41aa4d8cfaf1f4611ac730409d80fe02f404e490b87c61392448c34715f9221e33985cf216d1cae1a08f7e8e4b18bc29b465984f241ca13dc0751fe1002e30f800b110e224439589b1121619b422989f505ea0bac6ca8f9b0e4a09ec19e9009198e17e4a51865915e909ee6cb867308ca173c84b835b043617e430483210b5209ec9dd84031f32396c2358f8c93eb11945b184f3140a0bbc0808f9b241e39ba485c46519222d3c5d7890b13e126c62328b5f197a2ef4500890b85de040419894148e572244395917b1122242c6c7872a92172d7c64693b314012246443800b08ca22444858feb09e62f041758f9b13622bec13c8ea71eed26c619c91e2921732f49b38bbc9123221c005861f1122114c7f58907a1f22812448c891110e241c64848918c3e323489e8a00910f2244232867709e6002c30f8887121616b433c87f50ee626c49d6912b0ab20ce42468fb1066a)) (q (ReplayFast.packedGroup 6 0x3274277846d0c322b4a2ccc55b154113be12186331945090e2368639048616642778c528b3311b412184a30f7e46e2277c64909dd090e236866b0946143c319863918b2339466085ab0b6a17ec60c83ef08823f74a0387910f26320c3b587bb0b32201c20f85db048619141d3855916124df466f45fb88da18cc67284a30c721a5435986370bf615dc66f855b09e63f6256ec649276517ee2e4846d0c66339425185ab0c72316422985fd0bf617e499c8ce50b6a2c24739834f21622014400871f0f764224a0f84e70ab2165ca304adb8c8e13ba569c34d1ea51efe3f78c0f215111b63df8adb08da298431c8a7115a613d45478a7d21b22a1a56dc46d150e11b431c8a7115a6128c2d7861922992b4e236863315551efe556846d88da18cc67587bf16162b4c5ee83290946449c3f78345144218e462d947b19492b4e3198ceb0c72316c2518601283a50241918ca50292519c89347bf88da339c3198ceb094616ac31c8c5b0c3217f42dc82790f7e2f74661934120e61fdc2ad87bb19c2525c2208c1b0b9242623dfc27906520d1c893874b8e961fea236c4a30c6618e430c85f90d7a1db43df84fb08da304c6298ce50fe7114c3e7c5af228d11b627d84a30c6618e430c85ab08da30fc660914d180911b625185ab0bf21db4319863909f613e426d846d18b22c2460c844129223f72236c4f909f6128c2d585f90eda18e430c91b90fee1fd43f787bb0eb242cc3e784531fba2b4c5f9931b283e130c608855908da171c2a9852103e23cd23e7cadd17d21104a4b47bf9946327464785af23721fdc3dd8aef292e13ec2208bfa894718dc25187bf0f9e0cd450647cf8f9e18dc25187bf0c6617e456d87f30fee1eec65686bd199e425c2d68aff292e110460684fb15312b6e31b84a30f7e186466b834d0baa333a3e7c4a30f7e18dc30c8bc906521f3c66b8a6d8c9252ca3e7c63709461efc5e486390f9e311a3f9c7bf0c3219f23e7c329068a1fcc63b84f91531128e3df86370c7218642fc8c4909462b6c32182eb06961f3c6258a6d172a0a2c9188329282e1cbc3ef8c4505ba512c8954a6d8c72312431b87cf189650c41ae8a6c8f9f18e4624863709462b6c3df86430c3227d44ea4585a0aa2ca2251c6390c6e31246168637189218e4536864318921efc33486370c7218648f18c4b09f2308c27d845718722f9c2639079228e1e3c3c985850efa1dcc25187cea3c71ff45ca833928393126624800aa1031fd433c4cd58c661af2624c4cb0c3249220dfc1f1037e4fea3d1c34d23c514fe2d6853f0f4619e23dfc6370c66335431c8c490016312426590810f7d2f4e1a694c697a3170434b4bcf8c7a4aac9b24b6796ce4f1a5e6cc5518b215a46244bbb8a1a26aa5d9c5610ab633525d2c3dd07792c661f493f294a7294c58c8bba972f0bbc31086609713131c7ef4b1997a62e9458c8b97179e538ca684b1996322f345c48bb317a62e948599486979b2f448a484fb0d752c665e98ba51632131c5e74bc5869e400258ccbd129fe4bc427887dd17a62e945e68bcf0c824d6c7ef8bc51632454496c90d4a9ff2f4c5d28b97098653f63cc8506a38311042d685050fe219e25e8cbd1179e186c5dd8bd3174a131c91187df0d9219e45e7861b17762f4c5d284c724461f7c84485870f962eca8d1c3ef0b82501a5e9cbbb09f22f4ca7f8bd12a0e53f45e7863d0d2e20048448bb31fba2e5c22c88030ee613c431888050f52422c8d18bc523822f32a7fcbcf09f22f4ca7e94ff1ffe2e5aa7fc4f917a653f431e869710021b2430d91b90cfa2f1419983a329fd5426143862d0fa1541e27b8b88aa0b1b2433f550388f64ccaa80c32325e153fe8ab8b18a9fb2f342da84f917a553ee21e80af0a0143d60ee90f4a9f301fc05354f7819a0a0a0adc3e30072010c066815aa9eb3dd4728846b1ed9395e31087290ee64ac472b92e2a9e70cf449b54f1827640b2a61c12f01c6530aa77c6f7020d209e4139126a7974f2c00554e3898a42028e3c21b238d521e22b9078a6bf053c40550d59ff60e8c9af472b85fe0baca7187fd21fa1adc3958345290e0ddc3a387390d924354a6f85892696329a395c2f50e5553b677b94eb9dd61a1c77954e3a9c653a635d9148a9cf186ca72c2eb068a48c43a38376a90f1ff450e8a230c3648c43ef912b275a521aa71c2eb068a1ff428689df064e0ddc3a3873929be30da918c3292461538622b8934a9b7186c91187df24631ce4364923121a94b9e0ee92e6a543145c95053df869e4f7a96dc0bf25b55276338949ca1a30cf4868529180864a42103c5b9040d420e33a9082a2fb18748be456b8c4e15aaa60c55d19a5505e14594172241527e328949ea35719448d5949ea97b42243e552758eb21dcc93a54578ad2176a8e4c0752391514e2d593e38ad24d6c9bf85db8b6e11042ed5183a306417298ec62f0996187c3ac87731fe94b0e5518561154d3fd698e905c9933143c94f935a98cb0384961430384120c0a286cff500163264a6887e70d96319419384cb137e27dc220850ca46b16dc22094569feb4f8c0054c658c3e1194321828b0cde3fd400586bd099653449f18c990fbe0ca491a84f509b636f43e8845118c948d60058c991fea1ff487e519b8652466c33e50fd864e0ca45114ff585d61ff400584cb27c6326419183251fea) (ReplayFast.packedGroup 6 0x309e2f9864919852f362f98cc316a21e4c3d48bbf14062a3e1a4864708ae0c9c0a784ed0602518a2f9c5f3180a2d443c9948718de13e454745f389f62a3a236c66f0cf61fdc3f785f308d91ef628785af0f7a449a550ca8f179a1ea45df83291542189c312862316c230fc7fe8cac8d031a041844c178a32145c2be4bcd979a32ea5fec62326451a6634c8bfd0bd63fca5fed06b0bca1a625e6ccc30b6a16b43d48bbf06a6192483588010d92280c3d4934b177d2e762d6867a96a31cfc5018c8f0f522efc582c3270297053c0a544ef8f26201c3ca90db069213ba48fc5570aa60e2498f421f8526087c19045418b7a15023d4c7a919820cf448f4af982264eec93b47a9951e280c57c8cc30f522d8419b86270cfa1fbc60790a919752be63d48b61066e189c6478aa18cfa1fbc85984fb180a521c27c8c6e923f247c50187a916c22a849788cc1066e1adc17a82e31efd247e50187a916c22a849788cc1066e085448f891b05ea0b8c6c18af921ca0c641ae8a8e95f31ea45b082e3110e2be465d8ae586964422550ca030f522d8433a8c3f02022b9430086090c2613345504ae58f522d845018c3f0202085418f93bb1543280c3d48b6106620bd41718e528f53247c48d8243051a50cca18833915be32b43d492f1013e3fac550900695bf0ce4a19828d2452457c7fe94368f53323c6608cbb2866052419c82150cea188c8dc87f70fde2b7c3d490b309da16341f78c05206232d42ad93cf20e52b7e3f78c0f0fee1ecc65d943106860ce41468243089e17bc8368cc322d2406c57c92e919692a860dd90830d751fce04380288ef748ac2788c3e8c7317d42f785e906523ac231bd0fd13720cd45ef4633848600dc01a82ca8947090c0368037006a01aca06446384860b1c15f82cc85a3194484a42b99ebe1a1c7b942438c32128c121863908c6190422884c5154219b415c91b923f61fd43be87730cc60b4485e42b98486118c31c84c508a2190415c84a30c6e18cc30c87f30ab215a466891ab0ef61f7491147f38486118c31c84c50c821fcc15c84a30c6618642fc865f0fca1eec35e8aa70b56507c519909715bd2a86251824308c618e455086190b5e1fcc84084c50c821dcc9ad8a8495bf143452c4aa18fe618cc54447f38fe618e423182430946002c55087f90d96131428347f38486118c00582430c72190423184c50572128c31986190bf21af427d876d15ca1fcc56f85c722f52b962d5856927c64d6ca528ad495bf30547ee8c9e8fe7336c56f8c148c73118c12184a30016328c31c82b909f21fca525c6430aba460c99247f38c661fcc531824308c6002c3198a89295653423f9c63909ea0ae232cc215067208da31cc4630486196431c8a4a8cb32b9431cc4a304861fcc31c85b90cb12b9615c943106ba29ea3f9c6330486190c31c84a30c320bac63f85ab0ad2305a31cccd50c72118c15c82430bf21fcc5729097149714345d347f38486118c00584a30c662c1428682b909ea118c12184a30c6618642fc909714962e2c3f98bb4960b328c5824a4d8a1a2932525c50d17ad18e65e682430946118c15c86330bf21af400594bb0c722b9c32184f528a62b5231cd4bb001615a42d5876d0c7213d45258bfd0c864f8a525c45314c641e45a885da8c731db453f456f8c7e514a231cb9d0946090c2b791b90fea1dcc5258463057218e430c8c272446131c27c8b8e984f2e741218619184d15be5ce866908c6090c251850f0c7218645c98329224e1fd43f787310ee624c4321828b068a536c89582df02961f4c2b780e529b9292e5ce8463048618e430c8c271495312e19494da984f0ca4a724c1784f216e497d4b9d8c6618e415c8b9d09f229ca5cec6330c72090c251850f1882309c2638463173a186495394a095bf19041d485bd1895209e19a882688c7118c15c86391db229ba231c243094618642d5856908c6507ca2387c88cb315a430c865888c72f3415c86330c72118c56f4bcd8486128c2b48c5488c70d6ca1842b9857218e45e689df0c66317423182430946186419a8c17224d3166320903c85730ae45e68633155e128c8dc82430c86118c30c82430fea1dcca5d865e8f4f16bc3d391b88573090c25182b908c6315630c91b9182f511c3fa42b9979a090c3198c59094618cc5e68ce90b56118c60b87c9283e0ae45864c1788c6090c30c9446857318cc1218639283a1ad415c82eb1fe1118e25182430ad22f3431c8c5718ee128c31c82430ad22f3462b8ca1182e31542fe846298ab128ca448c54982f315431c8243094615a45e68c570aba33742d786690a1e46e43fb87ef2166305a651caa122f25342641c2eb2221305e2e485cb182e2c1ca27846d029250cc5ec4463a866118c8194c778a1a2f6262cc50d17bd31565e686330486128c2b48ce8888f05c42234c4b8aba43a2624c5b50c7a1fdc3fa87ef0f761dcc60785dd0cc20dbc25e4c458ffa2e4a5e7c33513a52f361218bcd094616bc31e861917cd2f361218619179a52ec9004bcd848618dc31986390c322f3462a82eb179d306e85991ae98333f74361c6c317a12f9e1a6921c958317042e18ac0979318f49b2928726b52bfe1a68ff695df0ca44da4aa18b5e4d02322c4c324e117ee1a98ac88be3191c6c7446382920fb423144efa1621a6c2c785f088db08242e242438486))) (q (q (ReplayFast.packedGroup 6 0x35146a784091ac212246518f111a9a10f46a594031a8210746a981310cba11223b2c7f319ca2fc46948765091212b403a8d5c9827371c6098db68ecb339405285a10b46025c01c86050c22184c30585fd1b5e03e48a087651c3f018c0cf4daf814a34a46d7817b24dd36be6b090cf0c0a184425f8da982f606626b0c0390c22184c28b8519009240644739139091212e407c4d29821a4c3c2d0841501b244b430884ad0bfa124c2d08cd70829043601c861100f201dc0318071028604325f8cce517df103c068912d01a2067c01c861100f201dc031810d895a043430885fd0742124c09d93eb021d1e9e31187a6919310246a847f39a52339430885fd0fe60f8420484ad092635440ba93508fe7434c67287f3219e35423f9cd4d018234a468d80a519ca166c2d086110a2e14642fe8d4f025e1fcc20d843d2032239c24d84b9270e34ac67980e100fe4abc05447f39a9a353c69488c919ca181430885170a3241346a5841d1ac21fcc07784bf1a56127c5f78bf11b2e354c2ae8bf29b2f184428b851b0bfa4e1ca014d6199ca34a468d85170a3633cc0b38d451aa235848608d7f8d7a3552224c5170a323044606855b0abe11226b0c3a11aaa1a1c2794d2999ca03a46b084891afe365c6a848c99a9a353c052859b0b4201140248d291a5610f44648d4a9b2f03a46b084890b4204ec0ba90170829360e2ca84be9aff03a46b084891aa2358e09d8175226535862568079022134a630286111a4b011402484be99cf04fc9f74ce59b5e337e04f86bc99bb05fc0cc4cdb88fe13ca66cc2991251335e09d8e1e995b010c65647f38a3a146c01987f299ab07cc668c25b2125333e2d18238832b03640ca418784be061a09bc1371e35078e01f81e30da1333630985fd045e0b2463c4cc39b26358414e8da8998315742ad80fa984f027c35a8c268bbb17748388b9c984f145c28c8577184d32ee28c851d03e6075264ecc9d008e166c2d1835921da32763098c9c8c6718cc4524cb587964732656c0350a3a146c04680e90051309e6e38c270a2e146407d94c119b9327664e940899470adc9074c9d82a2054c83b4c8f8402305a63ec5170a32080c1f2857c8ecb147428d8069291918fe31f876483a707dc0e94c77a246346a637c391092930fe2418c3e832b04d40ca40c9819201f262ecd631b2e0a846944c5b83ee424a629c6050c22184c30585fd02f205cc8a0457b8a2e146403a857a989316cc3119072984f14646134c3f87c612b2613cc270ad2156c6704c278a2e14646668cd6982717646bf4b699aa62da469f4c0581de34925eac59b0b464164849457b80e615ea5bad1c916c30f9c2264aa5954a17ca581ca2116fa040462d4aa58016310a550c5ad211d286600585f294070f448ad48a7a976198a441c457236515be2b788a700c6019c27184f7108d15be2b7806300ce130445d84e51406286445f861b22a20e8c2ac8aa10cbe1f7c364881b240a455c4414aa18c7a18fc46188d114a5286603180671281280e031806709c61aec27c884692834524272456f9282230c26088af1166234452988b70ade22ea4a0c8b3098222ec30e9200927b018c03384e291a3171c32894788f53186c2d685b50c7a1ea4468836b06da4bea468c7a90c3616b42da863d097a4d54402837126911ea62d6861b18924ee2385c3312001163e19b8b9c86ef19241a691148617234c468802884ef189c930948b165109468ae80a8841f1a1c35e40098092002208ec11d283103ee07d8c9c82d342cc3d040fb943203ec67386bb15fe200484486c9154233945018149029e46f45ea40fb94321ea407d816917aa053c14594df23e6301439f416981f6083c581835b21c233642c78aa481f7083c58187a90d7a03ec5ea82d916ea05a43a3908904a105a650c8331201903ee35e87a91432053c1938b610f2a1c3486d86cd02d20c1492b837701f60a145ba82e104860cfc164420f8f5228642f98941127a0c2c5ea814f064e083c39f89310f261b2c385874526be141c284816902d60de41e9812f018a09dc224430b86161af43d48c1303320d7419e821521a60c72609ca19067a1aa4a188ef906622dd25b0c4e909d6115c1f78c7d09ea304a185ca1916c2339419a830b187e1fba5b0cc2716c22f5261fd0b304a12d865b086312011309e50c814f064e083c39f8ff9180b1e4c6728a03a456452462947a98f520d145ea47a986860d2c5818aa50b1e336487087a90d79163e27c8c7d0436173c27d8c130b7a0ea42c78a03179b07249284943a5264c522c7c3ef0f96442c2a04251954a13e427d8942849b09442c7824c8d33170c34c4bbfa46646225b0ca1918a63fac19e821516ea0bd457c82e328412d6e19e821524f61a4a5a8c1490f992a8619a830b861619f2501c3ef290e452c211430b8c4e2dd43118ccf1ffa47f2180c457060248ec5ad830a928731f4a438c12927f115ca1747a9927e250c4b9477b84ea09a22f9c5f3191d150632585408e831934a0b45f38e821ea45df8a03029e17cc5508cc116a21e4c3bd868f0c6248ac61f47418f522efc501814f0be6330c1a48bcd18de1d0465a865518ba2d8492b873b21b61cc44048c27296e30141db85c92872155a62ecaa1067e33023a0caa119820cfc3a08b6098ab114c8d647418be6330c3d48bbf0692280c0a7874124ad) (ReplayFast.packedGroup 6 0x3ed47dc846b1cc5077636c81a303ba143445a41dd8db2068c00586d9034601b403781dd0fea51b447985810a3e23c2479c6d9034607743fa946d00d601bc27284cb11e215a47ea86bd0d0e24720eec1a30ee607742b490f111e3143437cc8b112ee22f20eec64320b9068e0d1835f1099068e454824111da01ac01a8033006e01b432182eb05160d1417d8ded1e5e395475788f311e20ca4a6d861b246204bc39787df259e0b7437c81dd034523ce476806d00de25dc47588e50b0215a47c346d9843623cc1ad8bd50db20c7419e8c050db30d6c10d86d900de01ac036806911da0bac17d86bd12ee23ac4728581033e15a477a4bd591e60d6c10d8bd50cee301487886d8980b1af492e4bd591e60d6c10d8bd5063a497419e86bc97ab2f545f8c33d12392f56036806b05f601bc4a682eb09ca434ca5d8ef08db3173c035806900da01bc870900f17aa09ca234c7dd08d21b625f7c61b27092f56007926691e723cc9e58950918323cc4a8850d11812da603f80bd258a53e259bd1790ccd2716150866092ef18bca4a491d842206e2473c0470086169c2ce82729193054414a94088f4f414491781d08e2749fc12193e68a3701dc03d81150222090c7ad44ad8ce219d41a0447788ee121430b44499432274a178c6050c2212fc1ed8d9083ff02ec0cf405785e21f5202ac05700aa1c5c3cb920d05ce15d20f1c3810755061e1e586d682e730ec2ae8c3881931ff44d4409b8192337404d40f78a322cdc07b8cc10ad22db204dcce5013603240c381731a260664207809b19ca03240f18cfd19e205840ba8d0082e7344c20490cf03c600e430885fd16de34a42568d0f270e05cc68681ff026a050467f82d51a1107fe6888d150a32067c039806101ae2f5468390291a09078e09d8d130912067c03a84ac830f032467285170a36500c0c38489089235720c3cce5013603240c381e307ca323c63e8d090072166c2d18d9702e634341378c5b05a634120b9c19902f205cc62989771c3d078e8678d12830f03240658d17033d032604d8ce51a0603241f28c8f18fa2324672809b1a06061c06483e5182e35046a68d1b025a146c28b940308ca010c01c85a10a3a07dc0fe8d3d1a7638bc0f18d4f219e1054042802901be041c97086f883c700fc69f80c71a3600b41e990f4830f146c28b80c90f4e500a064c8c91aa6032469d81e9005e146428e8d4d07aa061c61f8d4f03fe34fc0f180c711ce1c4c36a8d2b275234f466c91ca91cf32b469a86e11aa2103c6798081258d07fe0648cd51a7a061c02180390a3a146c0ff8cf3010a00a40738d2b05ae40e46a041ff83fe350404c8d3d0b421054244891d1a6107fe04c85a303fe4a6c11e47a7891235420c3cd531a9a0f5468d8bf119e603143d38187025a04bc6a0815b1a9d061e0648d3b19aa34f401f8d5303d200bc01c86d10dbe061ca028d34830f335469e80cd0086301469582db030e351a3d3cbf1199e03260648d5083c735046a9865d03c503266a980c91a8207bc4648d4d07aa145c8678d4f026219740f18ccd046208bc2448cad19e635144738d35018a352c0b280411bb9078e5b480fa8193354c4648d4d03f638c49e88299056a346c0648d4f025e3544207802d1a8a0f542d18cf3047603140b392d703c6334469e40c9808600e42d083e3219e051406484148f0b080c82144498b4203649cb40f78a3235bc59b409b99ca145c28c851b08921e9c20d904d013603dc256940307c21e123f9c5ab28a903de67280f70a32106c82685170fe525de30286110c26182c2fe806101a245023f9c5770f0b4c9c6da841d1b651bd640d87fd106903de6728cd70812036407b4493824e319207bc6110bfa44b4249409b8a32106c82680390c0a18446a5841d1a9a0f84204840b095a33cc232802b017a026c37086f50f0a03dc61f8d4f07921fcc69584bf093e1b5409589e703b613442b38c171aa51fce052804501ce44e40c2859481ef119430885fd1a36124c1728d2b027203da3d3c44919ca1e9c3f98d4b17de145c4738519203212e46958bf108ca168467984150136122437094d31a351fce6728cf9014a339401c86050c22184c30585190bfa1fcc4bb8049203227146b884b91b2e30424bbc5a10b36029421e851719ca1fcc1f285190afa02942cd85a3040207dc6bd8d6d04da091c4bb47f3814a166c2d085170a3234bc4e2843d0fe636ca697c0a50b361684694843d1b66145c28c87f29a5300e430286110c26182c28b85190bfa012480c88e71ae212e49c38c11a1a645024e2c5a10a32413480c84f70a2e239c24493971a511e9e22480a519ca166c2d085170a320e9c3d393b719f210f46da87f3938a1fcc4e14c0d982233046064cf9a546102c2048cf89a5304340cb4ca387923a0a5f7c40b254633ca3d3c3a7089202942cd85a1087e10f45f78ce51aa2145c28d89c3194615641f290c10f4e272a651c519138a145c4e187f31aa52fbe6728bef0892434c6514cf78912467a651cce5074e16842cd80a5087e10f440e80392272328c30286110bfa184c3058da92281328e1d386050c2230fc07384bf137a328c24489bb1382130c9518cf6994736e424f8d2e8fe715744e447658d52140a224cce50fe61d942248bf1881e3542224cd35007602942cd85a10a2e146c679802b18ee02f40b28c3f1aa2)) (q (ReplayFast.packedGroup 6 0x57c43f8877037216d40358069006600dc036806f20fe204c11c8871040a3d8a0afc63304ee147c0af800d0a6a21c41a98f528c6700340348033006e01b410a8283047114d61a782770a3e3d4c0af451f8c361894476446986aa11a213bc2770a3e1fbc607815f03721f0213bc2770a3f057ca3a91b90c3600dc46342778fde303c85141b9801a18f443e415f84ee057c01b88eb11323fec49285af0a3e06e431e80fa8a3f00341ab887a8373189c006887b0b8648e48d088b5064608540dc446984121a6213bc00d00d201b4141815f11d600dc7fd89250c46090c48e800d10f600cc11f86590646433445a41a383960dda0afc15f0346223c19982e3050e09dc41141a3869a1924312800d00d601a4036806f1b0a0a1c43789f51029057e3248625001a057c0d1887113ea20620afc62502bd0a6e3e08169a0c251d20afc649065252ca006c633001a1a5428f86770d6a08440af85350c3618f43358033006e08e40dc827506460a6c49291270ff61b340b4429b80d600d401b803900da14cc8ab855905fa22641778e5b0cc236547c68f31053611a2319c211001a147c29a861b0c7a16d42d681b906464d4a0afc5350a3e057c0068037007223ac3d485590ad214cc47245358a3e057c4768625006600dc10880fb0b5a14d433d8323047914d607d87bf0019147e0af800d006600dc28f853511da084411e8bf112260c8c19f88331172114c44d814f06920a2444e45358a3e2fc40af851f12ee18cc29a867905de01b403582fd006a01bc45888a9116a160440c85690202396233cc7fd001914d64bb800d006600dc44a821104722fc444c82750a6a2202319c51f058b0cfc162451f801a00cc01b8039129a084411e8239128a09d428f88a122ae0ce449588bd0a6b0d2499b451f801a00cc1088037047225142da8275047a0c8c87541a3851a128a0cdc2ef1ded05a61a682eb06e9057e00686950a6a1adc0068535006e3fec035803900da057c0b4819b12560bec641419b801a057c0b480371ff6066c28f80371ff6068a28fc61b001a18f428f85af17cd147e00688cf211e16b4492419b82d2156401b8ffb0d2a068c441819b11f22494920826b8ac2248a0cdc5590ad2157447d92410335068e4878569121905a62ac8535006e3fec493894d0c4605a46608939248223f4833891282d314d44a680371ff6249c46a85af211e244a0afc06d00de00dc7fd8581001a00d40198e031ce2057c49380fb0b5616d429a894d122620cc0b0909082bf00dc036806f1ff6160401a8e710066380c29a800d02be2514492861b0b5e19e4487882f0fde05840b4415f8a6a057c01a8e710066380c0358069106e058476692ad1e51057e3d4800d8346003428f89510a6a00dc7fd892d0c3a01b40378581129225444a9815f006a00dc3598e711e6e51d43fa8773138a09aa009c06b006a00e403780128a6b01ac01a803900de18c427880128a3f068c006864312a109ae4528243006a00e432f866109820b8424a86150c65057e0358069006e00e4036806f0ab215a429a892e802712449ab8496801f147c20b400d802613ec431801309f6215c0358069001e0034422884108b2214c42784c704d606740af880d109a3a82420c0350072211400984fb10ae125430c82430c6a18c4420885b10ce16bc33c87f50ee613d47f0884e908b004c035806f09ea138a009c037108a004c424845910be23f446a8913290e1e4c3fc91b9118f3fec493485f908a004c30d884908b200dc42f8ffb1199217e4228013119600e430d80370a6e231a424c8cb108a004c0358035007201bc24a84c109c613e4431884910ae186c8e0885e9197211400986190c6a232c27c88cd118e23f446a89270f9e244a466c8f71212233448c87cf88ae1f3a463c8cb09f2231c46788f9098e470449248c7a3721fe436588d92362231a46cd1b90fee1eec2d794571236243a465c8631092215c42d85af23721fdc3dd945710bd21164bb884510a6242448988cb121a13e447a84c70c82514c48748458c6225dc01a803911b2218c42d826b0a1e1874422891508b213c424b491590ae213c263890188ae528246cc06b006a00e403784f909c613c42484013802601bc433892111b2253427c83b91202131c3208915290e1e3c3be8773254a0ea449d949f0ab20bac3324bd5a1be521a48ec5af0b5a5254492491ba33223ea479c45726e923c62d6867e85473b3c1518eea91d30bac171889a91c3185424b48df86525352462c5f90c0e125a135c35b006a00e4462860104d6185424a426b8c12425c1ad821b0b9e01ac006806d00de138c27a84a704d63f8ca4f86bd12ee1602462c21b001e00340ab8320913b227427448c18c4a16b48a6484d829e211236cce49290a3a8a28fc3f30899068e36c81a31181077617790ca83471b640d1800f001a05720d1c6d900d6004c03781a303ba23b427288e1109a13e41af88df21c213ec26388e9077a147c46241dd83ba17cc00581dd80d601bc27281dc8a3f0ea47e441dd83ba132c035806d05f60bac7cc41dd8b9e22e40ee84f511fa244c478894d0c4a53820eec8f311aa01a403784c301f611342208fd083471b640d181dd1172246c28f85cf11e21af2479c8fd09f2218a478c3f32939147e46a806b00d201bc272844d01f611041a2851f06be218a28fc0350072) (q (ReplayFast.packedGroup 6 0x23da273c33121d50cae2c385e909cd077619581dc8fe314243f8867e925f185c2478391013524b62208bd483f7118c121807703f64f9c164431b852a054418d48a78c3e229a495d4bb29591b6e2878cc10c9a1b6a493d2f50dc1080e0fe8203059505a60b4934e924b10a427e4923a5522dac3168c468b7716ec2da8b0092430844a6c491f8792456a48ec0cb1c59134e09584d3221a00e22c6c34d1fb62bfa2c5c58d0b164652372c6e527e922568d3890e8bdf17942f78894923719fc33e85830bca42e234dc90f0d3642c43c99246923312ac08fc17b023d24560c090dc9227192448787930cd6114c273858d0b2241aca848800921f201c7fb490d894e13f2182c5f5060911b61a3846c9217082419485b904f216b4903873d0fee0c0c2f58b9c88db0ca4236490995763a8a3a5c34706521d2a436c4cb1fe91f5e802886c82130424164437986f2443c3eb474b8b5a09e43a5867e91ff0fd41c748fd804a009c1c788a1022123ee2d69279269d1fb6194834920d6200439c86c90cfa17ac3f648f9868e4dc247bc5f506110556074818902a923d60eb81d900f6009c1dd400d801a3272004c00d001123b600691a891d7003489f48e9801a3632472c00d244d236600689728eab00343aa48d5801a23fa467c00d193523360068e32919700349a648c7801a4aca45ec00d227522e600690828fd700343f548b5801a4502458c00d220122a600690e487f300341fc48a5801a421a450c00d21492276006907680530034014407d801a01f22fdc3570bf5226e30894cb0135212697188490fb92266339913c912b453c274462b8a1e18ac14387d08a37349c34641c38a3601dc03d8111022a00940e183a48e170d3c385488f8cda3152389c13f0e2522260208ca28f7b19a43de43018c8e0c02440c00b18890b7e32182de90ff18948a6485f8c46217a43ec675238d21ee2d78bfc81e704d407948798b3a247a2c7c6270b1d14fe30d853e905f18744174103824e040a0f1c3c503c521de05e94f890eb090c8e9478384861e0a163c243058d0b3612182cc8593090c1644871848645f2437c6212951219e1a291c48ad719a42b5486381263f9242fc66923f5216e2ce947290af19b490b4853a9764f52427c243200d213631692608a47187429145c58cda1712424c62126dd211630d929c9083188491e483b8c3a4d6241bd46b1dcd20ce30e9390905f18f49b048278c3a4eb2411c3e91c99206601891869027011c68f481184864e32406c00d07d60804880410381c2040a3b0c33d0ec11f0631692728f631954a3c47a980c6012402280670bf217fc31894188ebf17e42ff84be833b018c030819c8e83095ca7b42cb84860b2a37cc4ab23e11b4e36994bb0be6130c53e46d394d6299c2638a708d33033c2264477801a2c621d5c13f08ee1c4a003c6ed0ebe02a400383aa8cf30e041e283968cb300ac06286d28c67120c09f890a8b4f0ea4952457d80ea01cc2bf453d8c8216dc1d485610a7a156e3d8841e8a3f02bc2e8835922fd128e016802b1ba10e4e2d58641098e4f8a17ec641098e4d6a173c7730e62190c17392e305ba1564a2442478492091c7a442c59c42386c1228e2a84ef003430790e5216d0086010802502b9057e786836f1ded01be1e7839280db085c050823880d3090c14882cc807304ac08c40338e7e436c3c987fb09da161c33f401182c24b2a006c00d00d200440198878802318cc006806910e20a2c0368011065216bc311919d04ee2042019c0330072455a036c633001a01a41a2887080d30d2c0348633007200cc8ab88b10022206445c82eb104d01a6008803306520d1c034861b09460a1481f830280d300e40199157124e435c0084013aa0a1f1a008c033002600e48ab89450026003443f8279002624ac006806900da01bc2c08283002601b4006801103a221fc0af89530ac624ec2ad81cb1e7900ce006806900da0a0c0098633006509ae71b8fc304963d42035c5a7082500de22083a91f8d00ce1a0944c8027004c0068069006600dc0368283047d004e19f8012806b0d143a04013858a25dc006801100da01bc0e88659067a01b403582fd002609ac28f88e90069147e45a80fb0a1a23aa01ac06f12ee01b42be851f006a3e7228fc00d10fa22e4861889a84d7004c8a440358a3e09aa009c00d00da0cf403582fd00de1a1c342801309ca00d447490f910ea23b4444949911d519662e386510b02154a162c15f0cb20b14452465982be20ec198829900d601a40cf865900da254417e82ef29d519660af806b00d201b44a88feb114a0bf4177819f1ded14d60e585408a3f15a42ae8932837316ac290941e82bf147c32c815f03720b1429a41b9801a01a403682830a3e00dc83f415f8cb20034034806d0506147c0dc815f006e4f7c33c907f0df119e60dc865927be147c4bb9499058a225232cc1b92146147c006806900da0a0c01b865920fe22e232cc1b90a3e200439c93c1058a226a30cc5ab069e170c864906f213d14d631e81b9116a22640ee832b105d147e0af8945037209e428f453382c23aaa28fc15f129a057c4a281b90a3e24ac1ab93368a3f057c4a281b9006e00e48ab85370a66228430c855925dd07761449264806b01b403582fd006a00e445c888103ba22a213bc14f10ed06e6006887b001a01a40368283001a) (ReplayFast.packedGroup 6 0x11c639b87c508e238ea698c327066a2962679c4f10d7931de63b8cf28fd70d043f590329a5f2354606c8a906811d563aa8cca97cf0eac1588cca907709e441d489b9dfe378c0b28ea2815b02b45f38c0d0bfa168404d889b0722339c2084c0d8b9a19cc35e86310d2608b48174247848e0b125f3c0ad09f64c441f98415082e0f9c68f83a31af2527c2cc8f24976735c45f34b6b83e62aea056c0ad126e1af214fcbb3053e2dac5d9829f0bc647046064d0d8ac60ee401381d0995b089c2d4423b8b4608ea577c35d02ad248604380e902b9155e97886bc871725a42b0896c87132bbc50f415b9c9250f46f140ad8ce61a840568485027e52bc0878cdf208d02b61388b610d5202b411982351ff6346c35e8263225a0bd47738f250bb23b9205ad197071102b61388b610d4a1a8435e8631015a465c271838b00ee527c2ab80b50832478449040b5815a1af431891970716464c1178ffa815b4b648a886a10d4a344435e863129e634d46988271225a098c5b08673015a10641f1847509c601dc96f80b5292613fa05ad4770472527410b80b4815b1af431894f31a6208bc27f866725b21a843528d111a6a09c489686a92926096c0568cad02b634bc7858d0d1cf534be6978a08995b238465684969a6b19cc6eb4d318c623444350867302724cfa504ca0925a9248649082389a5f37546868f089a570f741df4229845216a2694c4750831332e09f91628ccf495413d84e28117021c045454d845a50b21c4c6730ac6527c1c4854c8027004c2ef46658cca17943334b6b8c46189c5b54c958b5618748a9935a8a6318d42984c7584f20de2605c02911420e3a14fcbb30ad215842d6861b18ea32548cc8c0a838f4ff431a81c6853b0a7c71e8e41053a390a5d9cbb31c9e332a512ca251e31349e1f590be8077010401d4d1f894e09c48124d1b87d616046bc80771a253456016802f0056374a54cc3e7001d2a5617585f28b33166454c85611529344e1ee91129a2317f444d4d0f85aa0b6c7a04d0d85aa0b6c76b4d09870613ec6b345998ad21662470c60111c1227607c889c944b3b9c2ec8f24907750ec512883b1461341e2e7916e87130e241dc4d05805e14841e890fe9a07079c0f78ed28547011c0f9807c853f0a8c14f82a11da1340610d835b04e533fe0c284be99fb00a4664c8d501f11b8e0628de48bc7178c2f945718dee1b8ca02456d8ae215b42b28cc89503010c5404cf9808e01f2678ce11017a3762672cce5018a03046e54ce59bbe02f470a4ca9869621da2f1c561195117862f185830bc117762d6861b0bb933662d2841499ab3c0c1b88ef699a315fc468807c999b01241ec807c807700ec7044cc1817e030c6e5438ba2860ee41c58496995b010c05a946f1141328e09781271ced32767388c9b1d2d061e02081869937138c272849b08ca323e3ea926d05c931f62d2867109e611ec8f74c658ce61402372c3cd07021b9262dc6a90d6d314e2d084128ddf107400286ef03c52cde6f081651d410ace12182b30c2d28367a181df1ea926be9048028912b114c44a485f8caa12fa41dc61b06660bbc59b93b88f8b058c0b28dd08e6f1cdc72147ab83021ac23c5ce23083a3dba299c5331bd518a6131862909e227623b3c7fd14391b6e263878b290d18a620f850d01f506fea6b87671442071420f81af01f6098c41a866f051e0a443048285141a16ac45284f113b627e422986290db628542e38c05037d1d9e15786010d26107c278850d0c8606bc4ec82eb107607144ea446f8f5626e220fc28d136a107c4db876705320a1413189ad0c8613c44d389ab29a252ec30f84530cda1f7c3ee87d121121dc4396859108de0b7c3e584928f230e74014441f851a1d9c20f89b91fee200436488030ee646e44d7848d0ab226d430d912a883f0a344d6828d13561f14147885f134a107ca4389a909f2256a20fc9750f221e4c3d987f9237226bc24685592252294c88d89b5074e26cc30d841e90bf0a343d547c5851a26ac14285cf18a613e44d4864f08ae217c4d7828d103607146324767851a0d144d98c5b069a26e427d84f9134a26ac4d489ad0882115c3e289b70ece26d488389a68f8b11042db85ad26ea41e41b687c48ecf0d141468c5b069a26e44d584fb134a0fbc4d989ad088213e44d489b5072614f44d78a5325e20abc63e441f888216dc1f7841f0ece51d2641c57707be41349cf4c7d91a2171c14786010a6e31948a1911a98cb0a3c14886130c1e1804452939d0b52087446a4c5b868a314a62ac45710ad314e146895a988f115c8b69486988b003443e4c3f914a40ca23bc14101b211da13bc61304ed304612190aa980b172ca4e4bfda0f6428a5f8c45909ae1252269d4bb09a52f9e2d0859b08792c6623c84f2951f0fa42264223834a412c02388a5044513760a184dc92370cd460d87ef123521b630f886c89df13bc5474379868e0c941bc476f89861dbc9a74b018ba253ea180c14f060125462e8895092ef007c4bb4abb83560752558c14f14a92a06066807c94cf25945408a4e938b0fcc2e4843c92ef007414b4973850e19242f64953808e07dc03e4951815e45ba4a6c76f259925261ab8974928b3aac76385d91d9922464a28891178525161a98ab09277402c0d64939829e1f32499d3e927d6057247bc7392112053c81084e90b2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38d474a87d70fa9357e0c5815f82be3ba247ac54b11e934ee0678b609a3f19c419e8d1e9a57194c35d4d1f9ace057268dc6850d79344627a86ba99e319d49104ce789f21aea660c4f716e9305e3ea86ff0dbe0272169c2d505a639fa2b8c0c50ae12e961f1883a96173fec4a9923f035a374a3d2cfc11f360dbc7bb45258f4a1492577c635268917ee2fd895792ae0d445ee49578bf62c2a37ac6f5107923163188145213a0bea1c1d2b907060fcca3e42c590c6255a06ec0dd05890a06140827f00f9218e4b689592932256a42dce491a763bfa40cc1f103b20a3c16341ab808e06ac3c8474d9c0a37340b08e0c8bc70fac81a452f8682138611a82ca818f03040638e2288eb16b43a68b9c8757330467843619d9639bc0b08e00858b4ec403e40ad8ce60d8405682c523fe04fc074810f27da24f46738d5f284a218ca1892b6858b0d8405693ed027e0eac2708f5915dd0a7e6938dae816b3a4c7a682d71f2902b61b080ad0ce6216c05a81891e724c6499d82c51b2902d61b080ad016a0a7c27f8159276e173484c429f8316438496c40b586c2216c056829f081a3644207840708ea35e411380b488eb173427d8bb30a9902d61b084db0a5e11946c892ff015a02d469584748adb235416644759c963ca473e8f1d1e2a3c3c2f1856d024e111440c429f88ea1abc14f91e909b634441b0854da066056223ac4db22a202b414f90e11b690a7e1b080ad09f6062c0ba92bf09b623148a49151073a02b41b0885b07c6138c0a284db1a2224f48708087098211d4686829e88eb19cc975854d0d5611d242dc36110b63ce40c48dff09b52bbe1f1841890b70d84056867309b64c6442d8d1b07d64b6460b863521c2171c328809315dd216e056836109b6216c8f48de302b242145d283e722a2347c8c98d911a952e962e68673087a2e948708651062a34a26f1c4ff10b702b41b084fb02ea4afc0c590e109b6452496c915104e2216c3588de30c124c6498282c9059608bc6bc4de3a5b2130414f4d9182ea4a226b7c153052600a26b3c09f01d9341e77b8e7d05ae3b7263bcec51c1e10747604a9992da257c286895a91834384683483b8832461420a83f507491fae4b7896312be23044ae436186c2136a3e2c22d0b511d561f98f2a8baf08b499843ab99ce120c20c4361953213fc2e686731ace1ab449e8361027e339c241848508fe344c1d58411267610621b0c93d153213fc1f985cd0ce60d841f38d1f09c604e42eb840d081634444708de308ba03e22ebc36107ce2a6427f8431251219cc6b386ad127a138c09c86670bae347c13883f30b9a1f1405691491ffa1d523e2c24318ee1f1436c8291051e10241cc8c0a8ccf17f430986111169175e54c84ff0ce6199c54c84ff25124c641f985cd015a45243f5847112b225bc1998f0286c34c646b38a9909fe02b43398e03058a2ecc2eb8667153213fc1f985cd015a359c98c82c517661ab41b08a9909fe02b46b747558eaa259c2d7896e86c319cc2398783245a0d82162c6732676342412f82c48baf2a6427f8bb32512359c05686730bae199e99c86668baf452478e8bb307e6173433984c1203a175c2ec922d107535be6b78d909c072a646ffc4ff07e6377a6f1c4010112084c6054c7798ee16a23e2c5a308ea185c23987c4913b010c99d80851139377e20a847b082537760b081631be9359e54c80ad21c24b648a892d92512352e2cc8f28918b509446286b095332a646a5835f0ccd352e54c8ddf257e4c6427d80ad2292130487092d922a2352c09f848308fe509420c86b10c124c4411882fb058e0a7a6a5c0ad21c24b648a88ddf263209c427d9149098244b46ee86091ace0a7a54cc0ad26324afc16284fb0ce6378c35686af03020d7c6f691971a962a6468d8ffb03e221e46fec04f082537b696c8d789bd728247944de3815a43846f14ddfa57e377c241847f083208cc6f54ddfa63202b48a48ddf0c1237ac333925d068208bc98282ca853f0a7c7944deb9bbe19446f1c0ad25b24afc1388de1a25a35e26efd2bf127a4c6427d80ad229219cc3b68ddd03220d743338341058a0e641218ffd1a362a6469581d723d622843c882910c2d37769888ddc90b7540c42d4ddd815a438496c876d257e199c6bc4dd99d2e3a142ec8e929bab084c11c4dd380ca1e426e8c3990f2134fe2ce80d901a234fa6e5c2db05ae3e226e3ce8f1d020b4c7444d3f9a7e47ba6dcc1e11e8936de35785a899ab33547744db58b323f626d9c48517cd36be29b85769b2f37ac70185d91bfd3656302921a9b1b36347284d85a47e36126c8cd1b1b09363673885d91cd936167e98f770bb23f6269ec5cf29390b1628c8517277e304a123c247058a34f47b34d7b9cd637f40b08ec29af3407c7744d299a5211f4239847b18a6185a694cd111a511d564b387550ad225b23aac96d12ca25845f7896e87572ecc21e8755075535be1f990b49adb0fdc04b40d59a4e03526b3d305059135868088abb059535360ac84709a97450c1d19192882316842084d4786de3b8220bc5a1082d34fe23d930c8f2322943c88c0a935f4e8418d89ae9a7b092c79d4aef8ce603b45778dd6913b184c308889c9a77058c7514d0d91aa0b2201dc03d007533ce020803d1ce902b605684da9533465c686949e8f8b2a6420c40ad99e602b239bc5ad11e5) (ReplayFast.packedGroup 6 0x1ac9ca84ab010e126c8e485330466173c88e91350af9035606a80cd010e01ac11986bb082d035606684f1019a19c4254868917ce1a1c03593950956021c24d850304660cf411791c90a6603548348f1d0dc6097c21a93331bae2bba12fd38f04be15f221ac3e308060e9412b80211b2109fe3ff822f0a6d035610083eb0bc61ffc141853708063012066c06b019a09fc3eb86bd01aa10ec21a85a481ab033406a86bd00d609fc3eb8087094e3c9c35e847b138a178c3f940d5819a01ac27a86b90a0a10ec21a84f301a916966ab911c84ff13dc066c06b019a135c26c827f128209fc254806b010e169435e85030d6208cc23e45a584fe474406686bd095601ac9ca827f0952021c24d85030ce608cc585427f894e12a40359395019a1af426c84d709f21694540827f274625322d2c4a900d64e540668087140608cc6c8845908fa251412187831bbe16946eb4a0380d608cc0c584a9095601ac9ca80cd0d7a021c24d8a0319b22c2e6d9857c9407339424d847f15dd25060218940929b355c2e98d88928b13642568341205a0c442548d28819b1af406649418502408a3f5c23326190336279806b019a1f5c04384a90a0608cc33987130fd64c3435847eb89e6474436c87ea8faf050c86e45df8b9e086c5b582728afb339457740cd80d61414066912d09f213cc2bdc6b91e4d141635e808700d6126c279823319b2129c254871309561412299d25504f61392282ce351f963f4c20e87d688fb167420a933308f613ca043c06b07ce1e1c1f9808709ea102c35d83e71281095612a82610b51102ea3e9254810f01ac1f38787087e0c8c27a840b04ea13040438aaf15220d344a6440b80d60f9c27b878681ab371488e40138b5a004a043c5ad0cfe1fdc3fc87bb0d96177c28285b5152501ae06a820f00d6021c6098d771aa9021e0358d170af6067c6aa406b81aa102c22c80870286251497c819f00e615f491f865508fa31f430b80611aee11ec2788d3f00d63fec2d48c1118190916898824504923872205c087128a050c976429f878e015a101ce671bf2058475e40dd8a663942043c0d5041e251406a80dd193611f423d80870caa0a7a043c0d5128a080c06e8c9b08b211f467880871aae517206ec0d5128a280c23e847b053e280c06a847d128a1164101865519e2035423d83eb0fb213c406e834122ae102a501c20301aa280c4a283eb25da01dc2bf865509e61a242528d2a940725141f592ed0272035410187d90936062450147b18b4a104a101c0d5041e080a06ec47b09b211f41f584f100d64ccc14f87b10caa377c06e85a501220fd46978d28840725141f580d50fb22dd464d84ab08f6136422c83eb09e2101c11a80a301423fec2c08065094e0e3c585820301f20a541a04b0b88f60fac2788407071e08d4051822d01422c2c101879105260d0264dcf5d081e13cc34482350a6d2dd64a283eb095603543ec8b74878b0e041e283ae982f30440d34b7589363ba46f280c315df392c6f28ea515de39f2501ce4b1bca39f460b8e16928b25146bb84ab128a0f9c06a840d0fb237045ba847b0936280a5bac94516ea13dc64d4a03940639f264dc94507ce03549698dc116ea102492084f322b2352a4a2c4ab1b82251497c8d78928b37046ec80d51b2e374c6f084d709b211fc6c68d79193605d40b089449bc337048e48de09ba703546e08d97095212946ec8dd308fa135c26c847f1a5636344a281611935374e8e494a71af1370610780d499834b0c5554ba58faa001c3814a03894600f46f28e4b1e523ba478781270faa07b40618a0295df1f5487d94048fe7106c232849b22a249042cc8cc0882f45245d2841883ef48fc0fb8576881715dc91f930103ef07dc84d40d5882e03541c5c1991e4d035606a84170a32145c2bb85991b81035620b840b0d762bbc1c584590ca619cc0cc8d1b17ce34ac24b86d90ce6035420285c70f890e2e57784590d76194c339841703320e2c68d8be70fe6125a577c6bb08160fac20b92ed1eba01dc03188c50afd28962f9800b14d523162e386730ca61c4c0cc8d1b118a289436c93030126374a512c7c5046a101429b48c592da258c4b2895f0e4223123f9c3910fe6231627a895c8fe725944b686bd0b6e11043f98967118a1aa477248e192da25c43fe895a8817105c1c5819914490e2e1c58de308b21aec68d86730ca62f9c27a930115de48fa1c5c4171bc611640cc86bb1a3619cc32988991a562f9c470840b072225b46fd924107163c926fdc43f12ba45442db87f312cd102e24b840b0db1378e6888b749ba722f46954819a3ce20626b7c1511add05560f9907c812b02540ae408d811a05522edc5ad0bb5373619892629b6b049c99a4d858b72481a45cc3151171359e01694c29933187464c48eb8caa23aa695ccf102b1080e03e88d5040533b678a93c51e1d33067e693c51f89105e20b92f91acd32761ce88d48d1717f43454417882e327409f841907c6120c272441799da327466084830d7a35dc20b84851aae12a45f34ced993a0f9c6764cc187ce19c467684850906452420b8d2b17cd32766b38ce7198211645778c9d225a01cc6c24c9d9aee359a504ca09193933066608ce708323c9c1f192d29b5f39a475f81611bf5365606c844c9b2312ac0c948818be622045524d6799ce3c9a3ebce011cde)) (q (ReplayFast.packedGroup 6 0x42cca438c09206232fc98d8cb8866f138c10a800d18e619d4649864f08ae331419b8cbf0b5a12842b590312705162e6388c91127e301a006c4e3001a3a9c2c545ed900620048c5888e8b17162c271800d18da2d0c335833d042a192414387cd18422be4a0a83310ef242a22c5c4e30bda00343238b5f191a115c2c5462d87e631122c5c66b050e1f3461e862d0b1625ca3e6c33d25e117b62da8647001a138c33a833d042a1f4c57c888108ae41d43e69407100a05242cb83ef0e3e17949979481063e0d0c14282950bda2534316889315722c9c13c824f118e072c5ae494d8b6a2cd46888ad8910316d46158b4f1b2e0404198834d06b239723e9c4e308e600323bcc8030c5a040469087d2801b138c4e287790c92138c33a8881001a24f699c84fc9103364444090b9197a2d8c6888afa910336446cb8c8c89c72204a7484e2925f317c64587e117ed23fe5758ae315a223360a7893e8a67181449744e38a66138c2f94737a28612522eecffd191115462b085dc8a671fac2f944a1998a1cdc6044139827202b450081390a6623341ae85e5027202b46368c8d08ae17cc32084c1029213ec60183ef09da1e3c3be877309420e9c1d48cb30b8e19442a8855905d61992466c139015a13ec6018c6d191a115c5de814f10270fbc27687a38f2a436c5824533827214cc1ae87a304e202b42f9821506420a146368cbd191a190430d8c5524b51e865de8c8d029e1e823d1c139029202b42f98cbd191a0cd43d1925a8a6704e405685f3098214ca3d1c0ad1ba631b23d0cc6d197a2ef464686410c360cbc22b87a116be13a43c987f9224e3ff465547a188ae0cbc1448ff910ae2efa34fcdb320a5175630d937924b5138e3fe8ba31782220c5d744738c6244da09cc13929d2136a09cc5f30272281c4f18a05110627c2138d4330ef104e61388139138a1de2138d3110d663c9c98885f304e2136c359813909fa19d498c84c108fe1e841f9911f081a311414189c5042a40c46f687a282731acc9888f270be61acc4a684fd09b609c449e9311098211cc23d847f0f4205246e78f031ffa1754057821107321a7c1f3840d0852138c46688ff0272351c409469f89fa17441f984db08fe377c5d98b010f8a344c30781450a5d17565f9869f0baa2f246574bf397e637623d0cdd90f4231c466c8cbc8f4318f430d925b1fd21fbc3d08c0f26ca32326eccc73198a324c92d8dd388ae4dca4a6c5f30bc6186c197894c82cf392c0b38de49b9f28fc6e0c3411e0536ce36c868708e1365e5758b4f1a2309e427345e5867a49f22eac69f1a22179432385d517460d545714d118d3e36442d690b91a224d4a6c8c5b5249d363619e869299b3191c2da87cd0d2e33646484d6da2a22ee23d8c41318a61ec467880ed0129351e1a0828f03760b2a697d12713f92bde23f8fb08d3f28046368cbf177a323434f8af69a533a3c7c482d71e95346e1b78f7e9a2f18c43464d118c46322266cc5ad24f12fce649814f17852f865f084cb17e533266518e46993707840f58f3e98fb02f470b4c6f91e248dc53745fd8bfa1844637809a98a7026c1c88c52944f228426f422186960d1451340978442025a60bc23b056608fa497c5fd0c2618444974be997d2131c5f04c119736131c5c74c0d981a132c2618b48981b2cc42638b3c86d73bf4783836b1de125064a08a30981702040418dce97cf08746b6431da65e0c741108790971349542e8922d24a90dc61b88ef91a8e3baa5bac8a123ae00a2438c56910e116962d285f296d7132c26189ea9617276c26389ce95df214c619448f8c0e123a064c0c913d50cb68f6899d14360cb44d94435886a2aa2563cb3f09862d32136c1cf04d91b3e4db86cf143d198630e8660918b23145554a8188ae50546104a2b8b6a1f32511d29f171128263128b9c9407084c014437186e20db41b58ede86e33bb41b88ee288c706ec23149c5a866062ca184945865225124a6cba31786419c5d74945864e28122f1c5e317812506515850d144d23163fe8a5886a32c341a88bde8ecf1d9c07d483781f61cac5ec481399921e423b3c76713651e8e65f8b5f197a18f431387a31fbd1fce05087908fd71cac5e147d79cca3aec0b08df68d9f1ff451145e38ffa33122d2ca070afb1ff44d64537906e3bca299ccbd18962ef2293ce911d2e14ec7404297852e305c6ea4505a8ee08e410b8c0a894b33ac3958bde8877436c293443594aa0d5451744198cfe0cac33e4417868e0c0a20ad08b211a19f21c3cc0f20050b16171858c84ff23dc1a480d484bf1b3c57f41f786920d3c56340d590021a6a043c287109901ae0358087272a033404f85170a321af427c85992541033635d8d54810f01ac0668671010e035426b845909b218c49ca825f04fe461411981f7095612a427b924117ce34ac8298a0884ff3444043425f80d64e5406680d50c62116426b80870d0e11fc23d823304fe456492084a909ee34ac8298dea81ab021c066867100d64ce42994087819a19c4043806b094a12a406a84f904be0e1c26b84d90c6236cc24b8f171a564e541ce91490fd61aa41199321082a1b6440983f71152235414082c4870f01ac06680d504be13e404387eb0466105c99084150832346c35483871026508c462940e84bf033427880cd0ce212a43448be701aa13e42528d2b0d0e) (ReplayFast.packedGroup 6 0x1f861a282e3260d1f4e32387d3162a2c4422b84c3183653f23e9c4a106921f068e18b328f5f2e7c3d6c7c10986492a3d1cfcf1fa11e8622094c48ef34c74401476b89862fa23a2c56128ea41c42ed46db88821b6a39dc0fb0b4e2db2399cc5917de1f7c2c394bc88774dac62c43558ab20e9ca4f8a5286070d5421d83028e5f18f430d829a8d871ff45da456b97ba0a242b5444988922b2a2b5cca519d615ac22b814f0cfa17bc42b46818bde484a335c149290114962d585248cd343440c591bc8cc30bd40af43f9a8fa4e841fc41cf8ac20bac1a581ce8c730bac31c437385c60cc413c834b03964454398874906e517d62fa82eb16a9197e325864119c118e61a583748bdb17b4579462b83960d2c14382e30e65093694c824c8be3186c3138b488bdb17c42948b588b7b17b464345418d86202a043c331010d108e2de83a90ed61ecc2118bcd0a8117d61778e068bdb521c60e45dfa4b615aa2eec5cb04dd162e30d856b96fa189c67544ef8ad23252271c7fd1865128619384ee82ab0554100856284db0864136449d86a60d42138c34504e1126630d865e88ab191c22b891a84e3186c1384305829e18e41a480330fc6415418244498ffa2c2220bc73d082d0e36193845484ef09dc5824271851609c4625433780662c1213bd0e31199052e83688010d924752006c00d09f6052a138c9352462127439782de829704e44f1800d029609c43e6844884e328044e089f107de115c502858b13fe17cc3f0861b0f5e422436484ed173a0524138414b827227044f18a01029627fc2f987e10f5e4224a4389f0829704e450089ad001a171c328827706be25fc0a581390be61124a4c8499132d052e0a58a0484ef00343288139135a19bc4f189f108ae09dc2f984490c8213c419b828b05d60d14602826310f2265c17a81c90c42510219bca0112fe5264131899684ef45dc006414b868e242a09cc00d09f6003419b813906ba43440068337027209dc0a5833d0b9e0d748b494810312177c832414b84ee17cc00584e3029509de0068337027214642e3865111a2128446484e304ee221c8b49253071a1a1467844e3866e1f3409c44a1801a0cdc09c835d11a2171c2f9800b0f9a2b64250826305ea2cd4198833d2651128628c868706364e8461f4139801a13ec09c41cfa0b617aca08413982720cdc0e78c6d174631ac62f814f0be60c9c582834505d6219c39d89310ad631a4250874504222d0c1ba833f26b9073e09c833709c619b422b81cf177a294c28885f3001615845c9884909e2098c58b41cf866e04e42718457029e17cc32183270bba073c4098c02839f14440a784570cda15842f681cf064e002c0a78be5164e219c7fe8bfe8bbb115c2ee8c00839f0fbc0e744e389c617ca2f6c62126ed138e320800b191a322c615892f0ac21ecc3f28b97169e12662788262839f13b488587e08297308461e81c117ca30ec56c87e10ac2417c3e4941e8273003409c8ba318be13ec0a78bed160a1cfc3c9880a8273003427d800d066e234432885c70ce604e42f9800b0c82052c24c845709c62e4c60284f10c62146443c83f7039e22948238a268bbb0fbca5a84ec89c7053c582873f180a1e4ca21449980162ebc6468c2b05d60a2c1a28c0510f2072416e87350fd2209c27185dd169d052e00585f50c56115c0a58b93158a0bac2f6414b8296126439f879311fd18ae5d78c8d0b0a2baa2fac323064e4bc45c94499829e0d1c104845509321cf42c383ef180609e46c245ed8c8217b43c787950ee6436c22a8bbd09e217d497845eda90e17b22fac5f5172e198458b90d5177117d62ac85691ad917b65c28c03218613c41318b268b0b0a2c17588f888cf1614233456b974631ac01a8ae285cf0a1c1734305860a51920a5c14b0bd9119e0a78f6b09d50cde006846706ba17cc19b8c6d197a32342c58cb30ad650c45af456b8a2219a422b884128e10cde006846706ba17d419b8cb7286217cc2b08511192219b4638845710922d8a19bc5f50be60034233835d09f616b430d8337286215aa19bc58f0fee1fd43d98773066e19aa2fac00d08ce162e1ae917689c7138c971452985c62b92233c4670be6002c5c98c3d18820cbc30d8b9d0fde42cc4988c2b029e2a0427685970f59119e0068467178213ec648814f0f46162a233c00d0c560d7c23385f30f4216b430d85f517462ebc8cc85288beb13ec2f991770ef113ae33d87ef2166053c27584e90b2e17d434047798b5a186c33d87ef12621fdc3d987f5125e19ac9fc94be8c570034233862b17462ef45d785ad11e614a2315c5f30f4217cc30d85ad0cf61fbc8598931051618aa335c5ad0c3624bc6359199180118ae2f6814f22421a045718597272517b68908aea8ad72d0c5a79199164d138e2ac856922a23222250c773066f1584971400d89420cdc00684e3089213c494044e3801a0cdc5008a070b6a12844f1899713e2191c34b880108ae19ac143862b13fa1d8427885ed13a5128600685a4866f128419b800d140e278c50085b513e22d44a1944a1801a26b419b8a0513c6281c4f8894506921e3456d880113a61b247fe8d2e866f003450289970c4e003450389e320ce27c2006c00d066e53a45524337801a331463984e30cea085419b8b6515be0ce4a0e8cb115fa324c2d78623066a19ec3fb87ef0f76))) (q (q (ReplayFast.packedGroup 6 0xa497e84550f4a13cc1ce931109290e1e00680010112053427d8175030249642cb8093068a3e821b9c215243247e42d442b985d62d22044c1390002053427d86a90d7a022419183270126111417a92f1181a136c1b5409396362c4c587892d1629022635e81390002022486982b90126146428b80f70aee354a049c6bd0d0a053435286a10ce6024c68f42b9a5e230341c340898d7a027c35e814d0ce6000409c86a50d520dcc34286870d42022417a8537046636cc779892922c6524c92a825b05a63c22044c6bd029a19cc00081390d4a1aa41b986850d4213ec0bf84550d0e1044221931112861a143438233011230347dd8f9706de0ae2208c9430e9a1f5c6f7836f1bd22dbc88e8787206e35ec6d7841d07e30bac5954373a5e2303426d8da31d6e3bf47d589432792128472f8f5f02c204346f9419b87e2110c0cd429d8912104a0cdd42b07e104361139330813b066c07d400180020bd429982f5021a06240c5814d00020cc4352829d013a0b8ca75429d86620b8c775410d8002043417a8532821b0bd40868001029a0cc433986a10d4a1aa4a15829d05c6350477584cd0d0a0fc214ec29d07e236cc3438410821b000417a8533029a0cc4000810d0992062417a86a50aae0dcc04ec673068208541718d41013a4cc4779409d9dda376c709809d0dba1b9c654410d8d520d7408644c980020bd4264853385c63bda264c2f5000250ac0a686a50aae0fc41b9c4f106e51046119853686e70b8c779429d86e20a741188470821b45246e04001829a04e427d9311128605d40bf817b0302000408690e106e603440cf8079077e439c1718f991c4e3e447ca91a5083a2f821b9d3c912860b8c1a4ce5b1d6605846f8410da792110c4a193110d4a0b8c1a483f10d0e37bc068819f00f2439c1b9810d08210dce33987c5080a40dc8658f8f1f263a1c7cb8e251f16127c20e93c486934f244a1931106623ab47298f7d02022bbc93e814f182100060a68443030205d44a1931106620dcc2fc86070d421aac8a483f1069204ec0cf810f01ae000468d8fa086934e1c1a48eb886e70534221818102fe05d498884fb0ce60dcc26487ab2292166c1a08777043e0e643008615052a1e4422a873689930dcc0a681750302110c4a193110ce61a941f884f10c6214cc22a808905c637ba1b9c14d0302250c19885570eda4bf47d08f7f06de3d92044d38701120dca250cf7d06de3e7a22ac13b22c50dce450821306e616a21f8c3410eee087c3098295187d0dce2fe8407285a12421a4cddd1cc109fe33986af0316175c829424d9e321a1c77d414d84fe05341a48b21049a2dfc19a8b590b16119a1a4c24d029a09fc5bf8335169a0d245978b59290e1e4c3fc85df0cf90d26126814d04fe2dfc19a8675184e2de447887fb0d9a0d2499c8abe869309e4a1f427f829a0934006833104fe319c64392050c4e1fdc3fc87bb0d96119c2848bad190211045fa8675184e085499c903115d231ec3838c8484ff0dcc13f8215029a0d24902867509fa40c43f78c0f0c4e197c1f88457050e215a1f8c5ed19410dce0a68c2704fe19d449e4349829a0934006827f07e22c3410a8ca70cea0d2460e903119d2338c325837286930d24a4343f1829a09346538675001a309c99c85bd069342cc3cc91b119d509fe1268341001a0534198827f240a1fe436591b10ad509fe6538bdf029e1ae478181751d71081e1a59224829b0534103425f981e2bfa103c7e3049a2d2c5a0833504bd05363f1814d066a115447d8b52829b191c126800d0fc609fc33a88a3113e2d5c22b8c1b0f32141c28484c923462cb410a862d20622ddc55e834d0b76429c5b88a2b280e20145fe81cb0aca05341f8871f040d09fe2cb8349168209fc5894349894211541a48b1489432c7c2508b568693191c1a487ed0f1a160c40086c92695165e1938335163d0936126813887f319341fc444582ea06042f2444380c2387a1fcc5bf0c550e1e26d8efc86fb0c9c13f434f8c7a0bbc1448349231a43da126c24d069e2de434e8b59169a24b4597862d157e09e42dc8671067a08549789031158e0d2c5b9850703961e7c3cd871f2112093c2cb87ca869f09341a78c810f5a53a462b434f849a0e1c34e834f15d209e4198828705c60df43a48729109a53a4614434f920a23241ac834f09f90e1e3d7824d0d3a1eb427e8671067a085497890311016314432f8372869f0cf41fc424d8d3a19c43f187c1111a222c5a38b410b6a0e1c592862d156a0d3c5e28279121e1a6c94183230d9620144048443088a141c38f86cd042a0dec81892f105d204c45a28b310d8a072c44a86e704991f063f1869d0c8e1f045a9845718361e6428384c30f9a2cea3e0c7e30d3a1ebc9a788070d961f0428384c30b6a501c2cb892d100a1c7c338834d0fa60c8c9788b231566085413c824f2062072c59c47d3978a1f3455947c1956e0d3c5e2832325e21f023d7c69d0c5a13f234ec7af0d3a2d345d68c6706621f8234ec7af0d3a2d1c5d38c61066209fa34ec7af0b6a1f8c5898b41064e23dc400869c870f1104284879b0f3242241c347af8fa61aec33891490f5e2c8459f8ac728522d623d7cc270fd21eba3e9c6bb22921f8c3e947e1829e1f823f4c7e92672202c63a87ad18ad202e3d68ae08fd31eb461b8c57125a2faa3f1c3310589) (ReplayFast.packedGroup 6 0x3ba47868e17049228ba1b3c1990a064ce481883670aee3c346bc8434852f460414b436586ca057a2ebc5bd0002066482945d380020e2a2dec00102b116ee1b3815e8b333c0c3938e4a8b1b03ec61294c88aab10bc6ca45338d66414a264c4c91dc1077600080fb155218f40ee44a18fe613ca1f8c3f114ad09ae512894104d6166407d8a6f153e292c54b43498b9a13d41a4406b80d602b2242c0d70a910bc659b8efc831f063c781400f8ce200042a489292292044c08a927f004a01e417884cd0c5e1a241d2800f10750bc662982f10da6353a222c15920a510b6450870c8823122407f43f1829e2a1a1dbca55150a2a9c5178a5f152e08241f787bc86df15dc6a5434998ca47a4656431d98ca47a43e2430d876e217a0eec001155228bc52081dd14a90b164d7815300510ae6036815c852f3c4c7258e171cfa463c5d28f1481ef03b4a2f400185ea0002044c1e703de3cda000c0f70112111400040a785b63d0a000c00109f2029c29985f30bae0b143f540a7857203dc00084f909ee02240c080a7272a412409d9149052e0c34a0d8f991cb652ec581430d8942449214bd3f70b7a3e22053c2b901ee000427c8089030205ec0bf90d309360a5ca0d8f551d663a247c48e2701ca0d2c05f8083014e1bac38087d50072396c2428fbe852f03dc15c800109f213dc044818102fe0a5c18683230b1a0d3432485f4861b331c208834d085a3e8214bc0f70572452204ec0dd06920dbc101408981ee0ae433482b901ee000427c84f7013a1f5c044419182ce345c9dd408983223bdc0c7941b058a02220c8c2331a2e128477b418fa9363a9204ec31d0e9a000407b8671057202746aa815f0322062c186804d07563c9c8298689204e1bbc774409d81ee1d3404f831d000213dc27c86710572057c0c7818b06c63c9c82982110d121c1c2428239052e217c80887090f36027405a431d857203dc33482b91abe000427b82b91e4e3bdc2068f1d013b0fc454a8441013a022208dc0252292044a07bc0f7000213e40bd87ab000203dc25c818f02f6061427c89290236011439b831d0f5d03de3d682b9000213e427b80f7064608cc2aa80d721a6067c09d862b0691155607b800109f21eaa07bc00109ee1eb415c849b01ee4bf406b8b6f21a605fc0c08241033e1e1c3c6813b1cc23a2c7148fa91d721f5406087c081ef000427c84f70f5a0ae43e68ef71e4e059c279823101a6103c203845901ee3fec3d78675042a16a4a138601270e2fc448684d905461ffc2aa85d30cd616ea3e6c00109f213dc3d682b90f9a1f4c3ebc1490b763bda3e9c21529020c7c92a8295021d1f3600084f90f5f000427b82b906821eba2fad41b0bea0fc457a85bc8f5b1eb405582b9000213e427b90d302fe05ec0c087cd06460d0410f862b0f4e3a246e58f428f9b0ae43c68e8b1efe0b547d047c1a00a35223d7c3870c563dfa3d6c2b9000213e466a87ab80020c8c15c84f70c563bda3cdc2b91ded1e3693e83868e9b0ae466a473b881a059a39bc4f310b503de9508c5d01ed1c9e0b18ea482cf059c781470d874618d424a46e7891203a404a84128d17439c087462d8dce3dc2242c67124fe1214477868b0c591c26873914902291bbe49482b91d4a3c5473e8ef71bca1bbc09480e503d600ac791891f25751c1e2ff860d0c0e184422c84cc8ddf0ae44778f26848b09147b48f3f0496388a2fdd1610bf51b9e7b78e231eda1bbc75543518e1a1fec3848c0f06a234a234ece951e9e0b5c7cd4297896e409c82382968d3707bc6dc465f8ce2027c08644a18bea506c1f884a10b79074e2a581d2892f116424b462d8952332a169cd0f05a63a1a224c449161916eea0d86490b7505960b28dda8c5717d4a0d83f1082a3aa22f6c34d0bf60d2c3958acc885b10b4193833115822c820b2c1651d35177e22c84be885b0cc4193842d16423ffc588449d91221274284435186a2496c2fd449d8f3212742fd8c0f0c360d4209ec13d1c31177633a8726893b1e6c3cc86c9181e19f41a8c49d06a2428c56545d7866222122dfd409043609a42ee8aba8b7b0b8c1758b3c8b7717d4a0d854107e1165e7c28e8d05ae3d221f8c2e307e10536067814c8b17328c664812b1c7113262648e9887b70f6c77d456b804e008c1dd8079021d10b659e8b7d163a2d544918adc829b10b40a64565927608e22abc34d0c92440c85345338be62d943fe8b168993058c71f44a18c92306215cc2b90d75121e1a68c4286e7027c1b9441184d20844827922e87b73a7c0b18e44870f0cc42cb42b989f200020cdc487266505361ed844c812722141938b0f16362c74588872116290006000813881130bd47528ef70bea053c1758b1c8003053427d8387011200040cd835d0316024c17a8ea505723bda0cdc14d09f6066c04490d1070e02240008093068a3c321c3c139070e05340cd8089000213ec0ba89432622104419e8092882310448a48c0c88233b2415c8f98870f05344a18089000213ec0ba818124b2024c1938eb91efe0ae60a785f483370e1c006819b000202240a684fb06820d7487082f51dee0ae42fa83f1125a521c8b5873a870f066c044921f00022d5c5a5800d029a13ec596948721661e648d88b7a83370e1c1a0814d06ba110c044867302ea05fc0cd925d043e1ddc1cc859b0d56250c3008615052a)) (q (ReplayFast.packedGroup 6 0x23427984110a0502366ab83ff0b5210bc2814003813a01c419c833f01da43cc036822f02b213cc04680e927da061424486e7012a4e6481288231aae4adc21792f30482379470b8ef71e4639f478a8d031e1e31f400140ed813a01b41128071067e0ce4121815b1aae0564279818b030a3c3407680f50552044c2ce809507e6100c6eb926b095213f2089c15b0312339403881851aae090c2d48ddf0826044c15e8296822710dc14b40f59ffa056c117833f0672090c16586090c2a03d40c887b102ba11f41d08015028e1ffc14085fa81db036c1ff84090b5210bc27e8b61225d02760368f2721a60772036c071067e01b40768113013a059e1608cd728ee08e204ec071067e06640bf818102f6110c076820309e60e640b38247056a0272123d4771baa104c450839d19f9059e5b781670e3a3652089c071067e01b407683390a6643cc15882c128ee044c2998239853a13ca089cd570a6601c41218dd5081208e410884f3021616ec1b1942b0a0a409c49240ed9e4e06640c08361056e1e92036c071067201b416080e9057101b603890d30672091c0ac818907560cfc0268185031613cc7868d5701da044c78e8ee91ffa51dc03682391a2a104c6ef815d04220e842c5829105964d1c7948d7903da0f540fb827d061f0d1c5ec40ed80e20cfc279833904860ffc20480ed04520abc21784fd1e2e44ba076c071048601b40ae926b052203b425493ef028a0b2a123c07121a60cfc2bd41dda09204ec1b041918c1e03d495b4167867e0ce4191843f0939044e15a815e80e301c404f80938d7a044a038c00f012601c40b3819124fa1aa48de4191801e024c7b0807082cf01c419e800e80e3059c0c88247012601c4007867524fa08543579330838f326c506419180e208cc000819902ce091c007840720661a94357866082cf1adc089c00103320bd408d8ef6812701c400786750002044c0b39269067a024c0c886830d4203b20c8d1e5080e0642049c001001e01c40898167067a024c93441678226003c19e86930d2218049da94b082270004038800f048e49a420382950226059c7f381918cea0c5c6db416782260004038824724d2003c049c295080e024c7f341138d7a01c4119800f061e00040cc866080e301c4000819905ea046c7798113041e05960cc8ef6822b0454245916282b71aec829411b85c60bac521411382ca3baa066c129026239da038c00f00020664038859b0c0a35440668c4f061e083c3584071801e19d4000815b022601c434186bb0d421a942a34071822601c400081990321044e35e815b09e601c40008199001e044c0b3892901d240b49cd848908f24b2408d87db0b9a439c999411b863218242818501097e10dc84c411382b613cc03880010332003c33a831502ce03a424584792802185c356809382360da2038c00f067a003c187831102b6000427986bd038e044c0498001001e056c0e384f3045e3fec35e8313064606640a48675213240c42e685771a9601c2089c113085e140c2e792f2838f1af40ad84f3001e0c3c1888313064600049818239038e0774049c503012613fa0eec6bd000206640a4800f213203fc2e691e11af201c20e3c30f0812044c21785032602438480a81c682b700040cc800f0692056c9dd94f303b90d260078311061e52c4123c0010332077635e8f2683370364812411b90fa140a089c3ff0bb9024e32984591132066c3584077a3d210f2038c00114822a1455386811551003e0008199001e0ef4038800f000206641b8867102361aec35092f1022a044c2668079004a18bc34183a500ee3bfc8628331012501de038811b0d761aa4007837106ce1a9435092f10ce2045426686830c5e01dc03c80010706439c214842708022e2499c91932076091c4a0411b86ce0dc40388929001e00040cc86910d1a345c08d88ef1a66045403c81dd069213fc3af83bb0b8e197c66a43498002066400783710d220d9c038868d1a6607741a48cd483bb00041b8800f0d221a342ff807111de331c33889290a064ce40ee436786e219c4038800f0b7a00040cc889b080a1a0c1b38371001e4bc21b8c6bd0002003c1c3830d83323c0a038c00f000206641de800f0b7a00040cc885b08e201c4338830d08161aa4352810d05ea00040cc837088171aec1864071801e16f400086bd00e110162de800f000206640c743bd813e0e1c6a2430d801e16f4000807183321662007c4ad0682027c007868500e20c341b3c4cd063b1a8435d430d8682003c34385bd0002066436c82330d761aa4000819905ea14da038c341001e1aec03882f512521aa4343800103323bcc73c82d51e1101c600786bb0d4a0d043428687013e12b42de800103321b643e28071080a125a038c341013e003c3528001033216f4343831d0db1003e1a0809f095a00040cc85d30d120d9c007830d099a0454089920f004a0074038850306df194c27f407180e201e404f83f32672102c05885bb0b9a13d432883bd08790c362e984f1068109ae356815e801f174c1b388ef12520d0404f84ad00021c24206842f086210a4213949d045213c4204844b001e045408987250c0e01dca2d81dd1dde527c356826a83bb00040cc81dd0a020c341b743678ba60d0404f84ad000206642eb8233046a08b41c1840d081e4cc439283670b9e171c35785771af2) (q (ReplayFast.packedGroup 6 0x27ac4e7850d135104560a78a588133026408a410d813204321a8c09908a90d3e04c9162869302646fe42b381320aca18cc09908c50c5e04c8d2a862b02643e2430f81321532027c099009d08a604c8228860702646eb42cb813234d2162c099187d088e04c822283f702640fd42c181321d0215fc09928150af604c887c8573026444c42b781321c4a15ac09921310abe04c88868557026499c42a981320afa14ec0990f050a5e04c93e685030264155427f813212d213ec099248909b604c933c84d70264408426781324cea12ec0992459096e04c933084af02642004255813222e2123c099208d08ee04c9032847302648134225813216a2107c0990c2d0836089923684070cd492d91d501f507de0e58edc83d32a1c5268a6882db05b407d41dd87020eba0e3c32f09d506b682a8fdc8357026433a943126720da20c8c353129106161f7853c82e74e84162416d8d8632820b5d29522e5059e84b83b282bf4f2c4ef415b85d603ea0aac959066625ba0a3c5b50b82271a0a2c3352869048ea4789a682430c941a740f980e6055207bc5c3060503b62dc80ec81eb172c13640ed868e415a04fc57d0be5026666f8dc30132110c04f400b8be6002c0068a6a813f027c07680f900e2026407b93b70bee03d207cc0f901da02642fb80f70c26335c16440f981da026406b80f30bee32ec07b93b70a2e146407c807118f204844cf8999133615746918d92824317dc6c38d1c81eb31e407a40f981da184c07b80990bee0b1c1188c5281eb09d430982c7264e330c07a40f781da03e4824819921a604ec11980f681f335fc3438d5481db027c35e80ed01f2335c9db80ed01f2336c60980fb1b7e4f441068cce81f303e407693af0b464f4a07cc0030a2e14642bb812081db027c09180ed1afe050c6b886110c26147411d80d101e64ab407c84a082474edc001820f2799048635e93cc81db027c07641139a6225bc194895a81ef1814305817f02f6199a07ac5170a3226644cd89a1217631244ce40ed8bfa13ca073c4b9024503360008198816b17cc0058172814f005c0318110813b05649649044813752ec6084003813a36a404e80a702764f5c001809d014e026c1c885a119ae104a053c003013a184c03880a7041a1382053c6050c22184c305824321a60664221817f116902760018099813e35fa04ac6fd00710236942930b0e45022e9368db48113186c3a2403b9b8e0b54053400380e20cfc35e800280431dac5f0400380e20ce419f8003004200ec0cc80d1041a110c5b780ab02f6060427c84fb033e438409d83bf0a5e351c6b0829109421a7201dc0210ce6000c1168071067e090c793803b05622c6430b86ab266100ee0018233045a00843398f2700e20cfc19c8323048600ec27c827f26621aac2e78d0901ee064c99e812102bd00ee339840d00e213cc9988ffd0b62171c2e785cd0aee35e41db4021800608cc04c807106720cfc19182990076008497c819901a20834055817b02fe06040cf804d0276351c3d381c704d2103405a80c71a5222441a6895706a23efc265816b02da0f4c6b34021807601c419f8003045a08cc19c80890116023487982b11632101c05080a30042355c27b8071048616a430b84bb277a057c1338d068043355c27e80710486008430b408d807601c419f8003048613cc20780a11aae023489784ab1e2e129c14882a90356341a046c071067e355c01d84f3000613f4119840d1ffa08b419c9339206215dc6bc83631e1a07dc1878b06811701c419f800304660ce404590f306c9022e01d8071067e000c12184f30a02140c207846508b24e1c24d841b094e33b2044c03b00e20cfc0018339048613cc49092eb081e022c297849500da355c78b406d828a4c6417d403b800608cc7938199041a06043d24021a062195a001c07106720cfc001808900da08bc01090d3033241242218b6f0bee05fc0c084f909f604ec6a382cb21c213cc14883bf1ba100860368089000619cc0388339067e090c01082b11632185c80d88990d5a1aac9d3911d0af213cc1f991e907fe0fdc08586e7032650ac6c4825b23d61e42010c06d045e0224001807106720cfc046905309e611940388ffd09f213ec68a8299031606240c2802121c20f0401d85771e5239f46f28e4b1daa3c540938c7d1b6a07a465a408d80e20ce4222406d8112000c038833f00da434c0cc844316de05ec0bf818109f213ec87084f3077e0e640b38d95048e06ec15788a101f21e42036c089000619cc0388339067e090c04690f305622c64036408d8112000c0388339067e3ba4829815909e6062c0c48185004213e427d8ffd21c20eac1e085771e5207b473e84a31bca392c70b8f15024e01fc49392c68113000c0388089045e3c9c0cc90490bee04ec16586090eda4bf2044c00300e23c9c8698199015605ec0bf8181118243841b082b703ae1a72036c26b0c2d000e038833f048601b4117809d0006434c97e819920924e5422185f702fe04ec165861509e62f9c64e8494800702740368225045e01c419f8339048603b487982b10006355c77b808d012a13cc11c84651ffa11fc23c848907e6185c27e9027271612ec2bb8f2901123b5478780cd1e3a33cc3718d04812b036c81283ff081216a421792f3089a439c12b825517ce09740338193035a23f40738028811b) (ReplayFast.packedGroup 6 0xa0e063887284e7239c15740778092010c03b84fe84c31164692419d880a22ba01ac41101ba104413988390ce2018400c8065006a0674171851b0d223354130828285c720c441a82e307fe073c41688d10d750b8e20884ab0dea0d644074261842208dc11e8261021900d640784ad10360c8c139883900c601840328067067e205417186f5082223441af882d006a0ffa256c273067a20e2208c411002e0054221815d2856203a208c06300c2067c407942b0292209441a8411107a18f42568541103912b6023851f09ee0ffc9b388208823234427c84fb105a20a4410881d0c96131c1d54273901e09cc418867708220ffc35a80c68823104440d8825106216b4139883d008e147c847881c882320c4139883d21522004364820b102e21ec208882b1ffa207a139c831106a23444168273039e0ffa139c83511a220b42d980470086173c10894a304e609d41ad85510652206a255c0470086173c68084ab101d031e0308065048209e406344ab80c60184021804500ca019c4999492894716dca6744a18ca23fba24ec3ff12ce25ac9ef896c892f190c2ea448f86960d14564438987120cd41938bda89170bac1718376817302e431c4487868a0a2c8f940f981f20a0a23cc24311aa083a21dc9f9275627aa21bc7590c890dde5218001133d01ae278806a86e706641588ef68677218c4b542b192da0bbc4ac406b856201ac19d800311c10ac6318868f00d724dc00184f5067618c4205845906e60ac4314806b09bd0dce1b9806b12d50dce4bb865308b246448ef8d25074603ac6c1810f16ea225c2b5945b0ac50cee2788b5a813f075c13784f90676286405a8631140e402404f4369884e09ba19dc26f19ce003212ac33b270250c4a19911704a909b613684b123e109be546896510b209bc2f98a2500e2000c1218369051a4e048b48a2d039e2a2c2e3901b08ba0b121b4c965000609bc527815914ce0d141938eb90d523ad2137ca8d12ca2a4c2da90a7069a200439c826f149e0c9c53391f484df09bc516821b0cea2a3454985b5214e200436488030e6225940d58a3b0416139c1bb8a9104ea072419e837304ce45d428141ab8356140a137ca8d152616d44b2824104f20da427394311475075e0068964834317e424740f581ea389c0cec06300ca0bea07ac047008a10ea06ec1810339031e1418004815310dc8a140059dd200140cc40098a8610dc98940059dd236a474281811ed2122c004849b1b523a140ba8eab01ca06040bf8e23007a121c02380a9018e009c0d080f50352069413789511e5a0f040178f6f093e3dd40a1800500fa34fc26e40c7890e06040bf87a68153121c0e881750302087c054400581060f9c1f18f711eda00141c0915c815306047b4848703ae43842f6400982ea3aac0bf8e23010636a474280e503023da40048f7500721c0c37680dd1ee2031c00293e11a9202a47b78f3f0482106c47a81751d5636a474280e500123dd401c87030dda05fc71180dd1ee2031c0c08f6901064f8479f8d49048211e223fc001143911e67bc925f03e23cb206ec1751d56002406e8f74801336a4742817503023da40bf84870286127400480d9092d00260ba817f093a050c24384790092002425392dd1b1640dc6ef447982fe3dc40638da91d0a05d47118f6f0c5a11fc1e38ba508f112761f383e307ba18b224bccf909170b6c79f40dd9b523a1407280390dfe1bcc0a484c119ae037472882e51eee1024a7a448781563ba223fc17f0f1511e63198e5088c710c434c40dd88c60372236c2990001061e1f4895282df07bc0c340ef81de05bc8e744298852450a231c40d1eed11560708481054253ba222c14f2755100e1a18402887b17442e5904c8877387416b8e0a84db09b4882443587ce1392045c08b0fa9102e22c86310571070650c80b591c610ec5c980b51886070453589d306ba000421a8138838310f456c81c104f230f20e0cc41038217cc30d840b179e19ea205cc410be610ec5c9843d15b21fdc3fd87bb0d9a18e41998b3515be30e49ec8c3c816b29ac205843b17260a341218a6b087a2b642e188e3001a1114620833b0c920d5c8358c2b1002422405a88e90caa0524427829d03e2113c84d84ed07de2f9205ac43d15b210ec5c983570b86192483588050f6630ec8948adf01691116535843b172619244e98001087a2b6456f8c390c4627d221ec43d13a60004535443d88762e4c146843d188645a400189d2887b10ec5c9843d0d2a1adc2798a6b06b2121c7e0443d88762e4c16c8ea6887710ec6218c3d2152200439c89d3160a30aa21dc42714d5105e194820908da179c2f585c5082d10d632988e4884f13e4006441186522822205c00113a5101627c872a8807052444a440190e212f205cc2e70e9102468db809101710ffe4c383650e5625d21dec44113050d964bf89750cde4db41458f0512f6193c1de8987098e0d944c280ad1b7a25f422b8c990fa226043ef843a877b261c7828985015a25fc4bd84c712ea0d149b683bd120225f21dec6a91b590eee13485ec876f192432789ee8767085c50140078182107400343ab8752311a1d2c243252d0e862718b90873b27644ed81cf13ad0246048822487231cac4cf438785f621d21c1c3271d390dc64c4897b12ea4db4a70897c86cf25b4138896086cb25e4286897486c3))))) (q (q (q (ReplayFast.packedGroup 6 0x25b44ac818b12de189c0ce87f50ee6063ca5d9222831f25640ce8287031d06760c5925b12dd063e4af895905de062c4b786270fea1ca43b982a5035e25ac89585590ad214c44b3417392b6063c1ff819f033a062c4ac834112b605cc17a86a91ef5067e0c5896f0ca60d9a0cec96d0ce6090c0ce820f089e062c422896e833b173c3398291051e064e01b825c831f256c0c5818f12dd05ce0c5896f0ce605cc2e683f304760aac4ad83ff031f1d2c4b5418d8c361cca0b9c18b12de05cc2ac896d0c3644ac0c5896f04de05cc2ac895d0fca1eec2ed896a82e725740b9818b12de45444b3826f12da46e43fb87bb246a25aa0b9c26f12d605cc056896112be062c26184f31fad05ce27a895d031625bc4b585ad02e6257a0c5c96b031a1a84137818d0d4a063c4af8631031613c497894f304c60c5c19d806b07fe47a4a4e418f88ca0634352895f04de25b44b1872112ba0ad454c418d9fd60bd41b9418b8316173c0c6418b92da258c1ff86730316257c22d845908ba13fc2e691e902d608920c5c72112ba17340c5418d92da19cc4b1818d12be1c844ae83f3057a2a620c6c45923d2089410c821d0069062e137896d0482113c0c5896112c61c844ae84f512e21274851863d0ef1062ea5d8641031606344ac833b1fbe1f9c36587a1056a25720c5c641089e17fc3f2818b05fa259a0c6c7bb031a51644b3418d8f761904227931d0f1e258c3e58587274a507a0c5c7750fca21b20b9c87f12c5004e009847882d7004c1d94169802605ca0aec01308ed055e009842c8223004c3f940f58026343206ec0130ad9031e0098d6e814f004c3c8409380260b12044c01325b901f6009880c80ef004c3c24067802623b2032c01311b1018e00988d480c3004c46740498026232a023c0131179011600988b08087004c45440378026229201ac013114100a600980288037004c03e40198ce6194c13e84f2802f0bac4f5401585d63ef40b58f828027110c01b803509f601840c580450026005c00a801900360374141830a806b010c030803506c5010e01b8061008e004c024804306be1d5427e4061806a064c01b4035806e12b401a40458d76018c030819f0d5200dc01a800100c60184021804500ca019ca499431126500de01a80470272024c468808910ba00dc42585cd00ed00de023885110c2004c02480368127011c28040898d4a01de023801300ed011e2218013006a018c0308049002e0054021804500ca019c044809311a23344023815d29262184432885d10aa211c2b0814f18ee0aba023c06300c20194033809319a22344221827309f2011c430886510ba20fc2b081cb1db5024e35d8089806a000c22180c70126055c27b803500c601840328067014e03d404489330b3103d6021803501ea004c0248947116e234c1978fa9083a3e92053c443018e024c0ab819d0be5022622180c70126055c04484f905c502260318017006a044404980890ade4b041978fb0811311640248443018e024c0ab84f7006a0114130885f1e060cbc0538a53011222ea0abc03510d2211c1978f028127031c049824300c601840248047002e011403280670cea0a340ab8111031a11642bf82b9138a2184434886510ba21ac2d6861b0a4e14fc16d90a082af031c049806300ca0e1a049c0930069031e3d4868c814f005c00a80190036236c18588dd0e5e235a009c06300c2067c00980c700c2019c22683f30ce200d400b8015085e13dc0ab806b014e12c420883150db1031e031806102d2004c00b8015032e031c0ab8410818f05a40308067089a0fcc009818f057a20fc430806300ca031c435803525021c2c421418f82d22144430806300ca018403380c710d600d49a788012112211c222885482d3063c031806102d2067c0c9c06300c2010c022806500ce24cc0c94169806a004c0008ea7018f031c030806709f61132063c015006a005c0ab801300c601840cb800309624bc40884013806a0184033844d018e12d4009894b116e251c430832f122211a40a785ef0b0642e2009c06100ce113406384b502d225542da88bf002600d427b89031272245a0b4c035002600040308067089a031c25a843f0976230c45784f7115a1dbc0b488ab0c463ff445944bb806a0cbc00985ad08d30184033844d087e00d427b87f10271004e0308067089a031c25a818f087e00d4031804700860194434886b108e16b42da832f08d2004c3bd883e896b00d427d84f510c221a4423885510a216b422290552695031e0308067089a031c255c5cd0569031e0c7943100c2019c22686b9006a19d400088610556031a116c73b1e4d063e0c791170316063e2218035096a103411684ab008e011462d9053031e43cc68344b5845a316c793422d896a08b2208c035081a13c420844b580c6005c13184b509e20442116c671095600d40318017021e000425884b50db208b48158256896b12c401a840d0d0e414a258c03508e2103442d44ab806a12ac256c9c5000112ae255834300c60184032806710d6218401a8063002e4b3440086c92866043c421858f10d246f45ad840d1b6512ae1ae82730d522184063c0c7107d04e609c826e8823029c34f4405867a0c7a171c955117e1ff44a7427386b609ca130c65304c10abe27a84f910950a0e021804509f6064c1af828281bb010c02480dd231d) (ReplayFast.packedGroup 6 0x35249f081b5048235ac0f88d5a824b016c67785130a22096c3ae81251a5a4e9c494849b04860ab41d7827f1b390496028804b00b6016409285150a26143c09580e51b424f94106870f0e321afc3a180831a16032c1ca8d9b09060f8c94881c30035096e02d80590a26143c3888751041a24a49078d2d08ca095609583971b42120c6cd420d8a2a143c14c82bb0419087628a850f29e21edc14c820d836a356a064c20d0432169204fc20d0192265c3138219013e28fc4d68a6d140d0866500809f019217cc30d86bd05d608744cb8529041608641ff87f5140e1dcc1ad946921c227fa10ec21d07fe17cc1758a0128622b7c1a1835b13fa20bc503421d8be6280406493dd15be27f2106c42701ed073e27c801682e705240aa416989ee03da064c09f1409005e4f480170192087200bc0c913de086c4f189e9019227bc4d481691a7a0d141b08017015a26f4220817309e2452413181a10d460bd41fe8f8082e7278c4f489bd088203244f789a902d20d841a280171a7a18c4056867309e2098c17a817306be3e0487383fd03230d3c248416793d2059c4f7820d0321059e0b389e882d30ffc0b3c69513d6059c0b48993067e067c978836082d31a540b382790b7252644d4833d039e35f44f389e50b8e418c0b983f502d108764f5816793da27bc30d821d0fea1cc43b981671352005c895828b068a190ca34855905ba51244f3416793da08743fa87730c36005c413946913ca279c56f8651132614a435e8166843b16b410593b913260c8c19489a9083e2b7c8b489e527ba0ffa10dc4fb01ed05a61ae831b02d108360648adf13ca16aca18834306720a3434a89eb076e10020c8c993043227b4106819107fe16d413c90eb06464bc44e7891313c10866854898b100108363388695055619244de89e1183253a44e7420988ba0a541074155814a0cf42f2835d120d029605294d702a902960aa80a5033e315a0aac0a502aa27620b2c19f0b2505560008a6e820300044fb400d801a09ba043c2eb098e3bdc0368f2280d713e40ac806a801f003c2c982f50002506c35d8164801f021c35d8feb001d021e89b824300020cf4978821515f20bd4043837702aa0404198811b1ca5021e89b86012962090c1a1862f067a4bc410a9243014a12f440187290002046c0438a3c82d726ac7ee89a48017002c5b58b0a82470ddc9e089b48213085c1fd8224816b005426d8c6309861e8a052c155021201c44ef80b51322276c05283650b7209e4a4c89a7073a0d2c6be85c705ce27543e4862f05a215642f082b5088226ea052c9db132219c42e780650556527409189a713760fb42db816b04ea11042db85cf05de0d141048769084205cc052835f245d0826310877305ce51a44eb416b85de0d146be837513aa1d243178e5682130554084816b13bd062e27c817282d7090c05a89db0ce2098c19f8015033e269c0c5836504122754246938922ae07149ce914507ca05ac81a865104d5082610485b90cda143c2d58569283e1f1c17b83ef02e613ec4dd418b8b9e0aac10889bb04b645142db8441047a27540d7861d0ad21492084c6710316098c19f80b50d76067c10685cf0422527412d914507ea0fdc8fc823d00c606ec0c9821b0ca61944056857716ce08642fb81092091086e12186710606091c6d985f701e9083613186bb033e0cfc1218671063a086c10681c5273a4514135816a841b0054106821d064e0d1c2a7838c843b2e6c5ca85ab0ad2507c3e48773104d083605a86bb041a005210dc6bb033e02d400a8279041b2b0c193814f0346083427d8ace84333c847808327182108360cc81591211068e22090df26bd062e12180030d19055634a86bb1fd6055431e86950d7616d49b188030e521dcc0388991172e15642b489d50c5e41a480481af2232269a0aac6950d763fac4ed800114e100566198155186e29a427c801482ab062c1d04015841a214c10c81a302aa00545c84219983e30d4138818b1721083661880b510a6307c27d8be3072630b41068559293e450c8ac8c350c364702106cbe3186202d44298c1f0c82083461a849926fe176a106c0b518622f8c2208853015a068c1af815517220d141758f831f7a3ee49458a8e802b30cc61884f9015a0d7c6178561068a00520aac2d902a9068e6188ad704f230cc05a84fb09f22f8c60f8853072630b44e880b5088201c4285879f0f764e942f0419f848650c47f5835d04a9062e0c58c37033e50c41ae8a688317062c0cfc9d1000229a20c5c695286229a461b835915ae2b7c61682150cea192405a8d8f100a1eec61885ab0c3209e461784a320622f8a0aac00113a103de4b580f712de05543f78c0f02e642a44b840f782e625c40c58959033e0ffc0d1895d06ae03dc856895b10061dcc19e896d056218f445392f112bd03de144832501ed068e4b6817312e2067c1ff85c304de0d5c85888030ee6062c4ac863d172e3f842ac8961248205cc4b88969033e0ffc0c5895906ae427c40187310345067e0cf817311c1067e0b9833d28a2259c4b5833d02e625c41a6821b248625b20cec80315fd063e1a194b083173fac0b986ba82ab19dc8dc896702aa3ff456f820d12bd055633b895902aa480a0b9c173031625bc0aa819d022505ce0c5896f02e6063c0cec28d06722b7c8b4896707fe25ac9ee896c831f)) (q (ReplayFast.packedGroup 6 0x26c40208d73007e38a46f386d080a7016c75c802b00aa3dfc7d7805900a62224370818280a7016c75c808100b201547bf8f03026a05ec0f581ef0b2a00fc7b28fb300a601847d4405b81de3c0a02ccf0302f616547308eb91bba015e06880f280ab3c0c0bd928f00e6404a029cfa313621b9201fcf7f03ce00fc799404d853201c2018c3d300620bcc7d4404b8256127c7d18fb3079600ac01e804b1eca014c33c852d0e9e1d0c3ad83c503c614e429d856708363d1c026805e80a700f47d98fa3093e04ac0258f6509820f2c029875b0f0213448b885f71e05014e0258f65079600ac1e281e30a7214ec2ae855f08363d1c926804d9ad202f4714404b879600ac06181ed0da21b1492687510eb619e42ae83c4808b00dc209403f9efe36ac0f081eb03de3d1c7b28fb30446009401f4041808201346b98fa4807f533497282230522042c164403187920f3c7d283851f4500be2b892ce804700046a6401d87d2112c00d40118022007401f8d9a8023350c00e8d9b006236841f18d9f002234b401e85150a26050c0118d3701ca011467a802b018a020435f86dd0096342c065801b005e5014690404b802234b40728054805f144c28a80111a5a008c69b80e5008a33d4015803d01021b046cf80c5003a366c0188da107c6012c03981db0da200bc1ea8da6808b00c497c8da0804700c46d0801d1b36008c23d8da4804700746cd80311b420f8c011849b09b9008e0088d2d003a366c0188da1008a3484070802d007a145428987d50dfe1c0c36080530046015c67a944500fe111c6854057803a366c0188da1008a348401683e31b3e0044696803d009633bc04482bf03b6342c06086d6804700746cd80111a5a367c0188da1008a348402b8d9d070a1f5438287170a2a143c02e83d51b4e4b9401140578a26144414f40538286014c68580cb02e2065a022c483233d00c66a18d9f003a366c0088d2d007a012c28a8513008a34846d28cf70912103c9958d3719ea037c01580810d82015437f8d0b0062046202ac0c1003a366c0088d2d007a012c28a85130d82015437f841b083a04646ce849b2285011600e8d9b002234b401e802d01c2011424d849f0062367468583d9228602a481b80c1083601540418d3702ea0c3a02ac5150a260942029c01d1b3601fc2078cf4808b004469680e1005a0f4c00e8d9b007a145428985110faa015c37f8d9d0d8236942078cf500fe0204685891d1a6d00c600e8d9b002234b424d849f1ae6367200ec01d006236842878513079e0e52018c01d0a26143c0228d9f07ce350c0a1803105860e5a022c5130a1e00741e683948063014c6a1401d803a350a017c0111a5a04fc03b89530089008e0d98d5a803b00c4029801d08ca008c6d0846b1a4204ec96893c9005e34da011c7530dc201546cf80230196034468592b519e9008e3a780310046529a02ac14300a60074232843480a7004469683cf079a0f446d08d9f1b4e050c06c818702ba01166b582d71b0100763a186fb0e9e1d6c01880111a5a00f428a85130a22007469080e105ca36d435f82990002011469b805319ea01fc68584470196106c1d68e2d1b39014e00e87430df600446968d2105ca144c018874f007a145407086bf1b6a0a6400080451a6e012c67782bf1a16405c0a08d810542356c1188d7503d602fc02f40459a420044677814902c2020c67a889d1a1500763a78031002234b401e8cef0a2a144c00e80df01d21afc69b80830102342c67a802304cd00be14c874f0eae1c5c0088d2d007a33bc28a85130a1e039435f80830102342c67a826702fa06dc6cc8d5b05aa0aec6c0401d806204ec3a1874f021e0074011c0111a5a00f428a851302ea05fc69b8d0b01ca011200ec0111a5a00f40258549090a02ec6ba805f03d607946c082bb1ab500466a181350022366c288817b01ce165493786f91b3a348424d8da1079207749e1805a8023350c02a8d3700a61654690802f1aea33bc09a926f239e0094011801d00fa369c02c80691b0203d438a852b0dee356c008901719e901f6029926f093604d40178d75007e367c28985110a1e07b41ea85d90ae61ed43ad83af01ce3672034c01d004600946908cef00b2360407a81eb024a14ac6ad405988c2386403482810caa3d5a02ac0ef1a85014e0bd8d4280a30e1421591db0a9606a42128224808b020c35f402f805e00fe2048da4805f350c09b8d810a22143c01f8da107c601f402280591b4e1a6c0fc8d6b1ab600bc8f893a702f205dc6908d991a160a8412592e6805f00bc288850f00a2014c02a8762807f035c09a81371b02367c02585150a220f4c09482a3003635ac0ed820103f200fc6d38d5b01c600bc3da87b90f2e017c38d86590182073467a8d0b048202140bb80b082530f4c09a85130a220f941ec8da71b3a038c3da875b0a8a0eba092c5150a1e0a840da40e38a22143c32e81ef07ae15d202dc5130a1e11ac1cb405983e60112029c4af1b3a0104025805107960962028c5130a22126c2578d9d07960eba025cd4300b60164289850f009603bc6968127025234846c0919f043a119438c874304a9012e0258d81026204b40948da11a422464696404b9a6e049469082f5024e34b40978da101c6014c028804b00b233bc28a85130a1e0a64121826d02f205dc6cc8d0b01061b0436386e90e2e) (q (ReplayFast.packedGroup 6 0x490a02ac0550c360dda02ac99d00962b4c4d1405380960e42026d0a920c24d0a025c377133a03dc213804d0d7a062c4c984c70d2a012c0568053033246c478f86a90f3a1a1c1b5877305c21992029c18b132613ec4c786db1329014646f8006809b03dc02684fb131d01360c581d7009a0ffc0c58993133a110420d85b700a6266c02883ef1329014e1ff899d031602b4870835d131a09e43a58005134209ec3c3914900163f42028c3a90ab614d2026c18b13262674220876d0ca20ddc4cd81851329012e1bb85590ad2266402583ff009a263428691511321012e2ac89a306ee15844cd86510b8e154c2b4804b133101364d180650d79012e12081f120d21af2020c4fb243500fe0008144807b19d4104403b8426159201cc3590b7d00c619a8466805f00ec694402d85a6165a015cebd02c6399a009c063002609f418c8046804b2ac45424009822a2a22003cf03000e36ac66e8e29018202f405f8fa91bea3d940048b6f0aa900261138256800f00b47bf8031000e3ebc00484c31e0600bc71480251d1600ac73080e10bee00141868175030200e475c8fa10e06020c1248132805b3c0c0128e8b05aa48447d040099e060094745802b1cc203840938041000e3ebc0128e8b0096127c7d2849b007e3ea41e9802b1cc2049c016803d1b561bdc36b804d1efe11540f081eb03de3ccc7a38f651f6606942a581d3001215e41298224809b0094745803d005639840168127000e3ebc01f8fa907a61bdc36b804b093e3e9424d8f030bee00140f681df00bd012e0038faf004a3a2c0158e6101c2012c04a86f080970094745802b1cc2049c0708f03008304140838299019900fe781803f03363e9201fc0071f5e0094745802b1cc20384093803d0792127c02080590096036401f8fa300a201340464051804a3a2c0158e6101c2049c996404b805639840128e8b045a323a020c007005626c42048fb0807f0f8401f402f800e3ebc01783c307a6118c7d4402f80823e940258fa91e0605fc86980cb004a00ac6d58eb9113a37d4028802f000e3ebc0158e61004a3a2c01f81610102014a01fc1db007e050400d4053805a1b540784051819642ba025c0071f5e0094745849f005610c4028817f2572118c6fa83e107d226c40254051800e00ac73080251d1608b47d88c8f081226c2020cf030872032c132817f123a02cc89a8df5016e3ae4047814d1b563ea4017843d044900be00380251d1600ac7308127136200ba018c041093604e401840418062001c7d780251d1600ac73080e10082133c0188041000e3ebc0128e8b0056398407084d28083001c7d7802b07a60f3c1eb83c91f523e8c7d98fa5045a05747bf80251d1636ac16b80511e8d00c60158e6100620094745809f0532124a018c0071f5e0094745802b1cc20384093803d0936127c7d28031020a1bdc02093db1ab2015c7d44041804a3a2c0158e6101c2049c01881050df61e240038faf00ba135478181db05da47647bf4031800e3ebc26285f2800f00c40208fa91e060154714800700a501560bf93f080a70ba40368f7e8063015402980411f520094745802b1cc20384093803d00b20f1c1e68fa51f46129c01884da80ab01547814059805a196c36b80710dee0b3a02ac0411f5202ec06094a702fe38a2029c46500820094745802b1cc2015403a807900f60f741f58fa51f62014c0d887d480a73ecc7d480251d1600ac7308127005a1bfc38186f300b205bc7bf805321de040a02cc02b004a36ac06280c11e0637d471492ad02fe227202ac46525a63c0a003c0251d1600ac73080e1024e126c25381191f4a1c0c1e3800680a7014c1218070808335dc781402b9e0600ac66b8fa880573c0c02c80cb01a238a46fa802b0dfe1b7c95a402b8082015475c805901763c0c06b8005019638a40688df50056016c7d783d300c2106c03a841d1f4a0ee401380251d1601cc072803900d2352496d824103a23d1a034cf0300b203446fa804100aa3ae405d80d7000a032c714802b00b63ebc1e98061083610747d291431f4601d41dc837f18161bac37487530dbe01bc9fa84c3027101860128e8b01ca4a6437587010daa4aec0f681df1f4a017e7d990411e8d016e02c80750fb23ec202ccd5d1e05015678181751e0603a4a7892110139010678181991e0605d475c80551f4a3ec425b84b3004a3a2c07280591f4601047d783cf09363c0c09d8dab0132090c159803904723ccc38182ad1efe07fc2404055804a3ae402083a70ebe016c232805480b701647d18381004a3a2c07280411f5e126c01c86ff0ea201ba020caf700810166781805909060f8c09d84e480b301646fa8faf09363c0c02d805f1ac63ae202fcf03004a3a2c09d80e5010200e438186ed00be44ca02dcfaf1f523ec41e9848900b5017e781813b02fe06047148fa1017a21dc9f082491e8e3d9406b81f319f233341f08fa5257a3ea202dc0251d163c0c8cf8eb901ca00ac7d7812b093604ec01e8fa9018a00e438186d703b60bec01f4059881e3ec202bc4291f4501567d880538d1a13ca020cdab09520ada018c47b1f610096781817b0df23c0c0bd8025006237d406281951f5100960128df50063015c781402580aa3dfc7d7813100b6016475c8f03026a05ec0298fa5097200c407e811f004a39841798fa9005e00ac7bf8faf0262) (ReplayFast.packedGroup 6 0x13ec010401fa5e20704024800b001e011c00f84c72976214c0528b8f1846053c19388670b19007e9788047005a007c0058063001e136c77e8feb04c6090c33893b5138a164c1b58f070d421a941b682a905961324086847080c7003c97884db1dfa002c023802d003e3fac33893b50a0247a40b2836b1e0e1a84352815906da0aa411282f1044e1322023c047001e4bc426d800b0ce201c412182631fd6164c0b293b50d421a9418182f11e0e101c69e848e808f4bc400580630002271400592f100c600047f582430026070400786710b2603ec35086a509f60c0c0108441049a011c873829680c7003c369401383820cc419383770026130c0528b9a8027003c6318ba9033e0a340098c848093018c038800a803f015c0cc800f25e2289426d8c0d05ea046c778400b801e007c016805304c613c400580c90ce2164c0b280170c82012402a806300ca26ec4ec89d505560bf429184ef07fe1f943dd81b880cb003c00b84570cda19040168053067e0324032806f2971019610d89c280c7164c13184f1067e090c3389157091a07148a29389073e08047f68211042e4954328829701b901565dd8014809300b402982430192003c024801513ee0e4c3d0807513e5012632086db23ee41e41d589d90f1e284c2e384a0803f032400789f90092272400f826309e2015200fc9f90092272400780c9003e01564ed800b077a03ea00fc63109e236344da8345009218c400f8a2109e2003c07d80ad13d627248a48d8d136a01541ff8d3d00c60324220867100ca06645b7808906be40dc1d18fb723260ea450a4065a76a3c22031c4f10c6219c41fe90e70342064202ac0530916430a024c01f0436288200fc9f90ce21a5400f89c905560ffc85188010e7201242c9812280931a5419e92f1226e1804009401f801e27e48d189ea801f003c038801e808f01a442d401f81ee13e400f402986ba3f9a00fc01f001e014c01689f914420d34a74891313b5007e007807080270cf47f380a508060854202400f8b26003c00f833f048619c40cf86530572102c0ac801308c2117c014804703f601241cc80370581003e131860905220a3c1468593011a007c27a81590c2a06647f5867100d61a9404880370732018c007838f081e0e6c02a92550239003e2c98feb0d4a0a3c148828d00ca0234035801f02b219c427a8091073223ac03181990486129c1c28c8322ae08840078f0729763c2c5b3808e811b19c42e7819280cb007c2c984f50eca3faa014c33f0ce2181c230845f0026028401440559fd60cfc3388c17047e36cc0df401f99ce3faa009c027003e004a007c00f01f500b6046805509f60a64000802d137e13e44de866d00aa02342138fe1098e115c3ef90890f961644437402d80aa0234213802d09f201947f087df2112025402a808d084e0a6400084f900ca3f843f386cb0f4227da032c055011a00b414c800102ce01941ff409587de3f740b99392805b00b414c808d000202544d9809d002e3f843f386cb013e1e844d2409f811a13ec02a409d811a13e402a402d8532023400080c905de0a2402a8299011a000404f86411fc21f7c3ee87390e5a4f041ff835f05ea0d1404e91151ef63e2408b81c90d0e00b204fc2ff00aa0a640468001039d02761a282de80ab027431e8055172e097c3ee4055813a048414c808d0002027402a809f09ee051a04fc299011a0004064809d0c42027c00b84c72401027e14c808d0002027417a85c307fe0d64054405585320234000848b0192027431e8621016652ec04f84c700161a5c14388030aae1ca402a9501054d027e14c808d0002027405994bb013e02c45298561136502c605884f7011902ce31e8fdf0fba303c9b140b1853202340aa82f5013a4e3c054c6bb17a5027e14c808d0916027431e86710caa1a5c40187731fbe229c260809f02aa02943188459041e33fc1da80c6813f0a64046800129d2269a04ec299011a00040af808d0532000439584731371026632084571445025614c808d00020322046c08d01ed023ea5d8a6e811b0a6417a819905de0cc4a76408b8d76001a044c49103420d42042c2eb069a20ba041cbb50a1a0052040c00f1556020455680f70f7e080a040c5f301022984220800f155616b43f8833501ed020633985cd0556003c5558a310e960ad452b400f81ee066400780811462021413c80031dc2020c198819f06ed02160408a3104ea021419f833d06ee0de452b408581ee003c0cc8083033e01c2041c0f714ae05641f88382810303dc0078a870ce217cc03282ab14ae068c53040338cfa19fc2f485eb0b1200cc184407f8652539a03ec28f23d606ec16381f5074901de2d78a0a80eb49d43ce4073829e07a2037c5690c3a417464c84ef0fbe0a140d78771060e0b32036d4e305f901a6238840d07b50186541814f14a101461a0805080bf0d2c1ff405d8882142202dc459057100fe56f803e80b301c407b40578002014a02ac08b08da323a029c04b00a62632025c377133a015c4d0899500aa263c0258aa11345015e02589a30c7a01544c78bd110061dcc4ce91370c5e209c4cc4055932a012c4d180c902d2264c323845718361e6402a89910986141a02ac04b134626540b4899300aa13c44d0888306ed015602589a3133a014c4c6805513421d8410a833d1b1a26641bb8601031e)))) (q (q (ReplayFast.packedGroup 6 0x22427c80488113022402484ad016102260448083011a01d41a980c300de0c040584089809213ec0448075011a004413b806e813b1a54019800880f706248b34027a1c24bdc1e083bf004e01ec13d81d50489026e0bf80b68013002404e40778066496a005c033000d002605280e100121eec02480cb0b720314005937b00d5002e05280e10042001492a80c500121c7c02480cb0b72002c2ac80e50ac6527c24685c721c203e40e4806d218e0d0c06d80d301da0bbc127809b1f2a081483181f1086608f40598441017d002e02480a5019600243dd941f0b12031407080f701762b7c00580df00ee02e403640bb814a012406580c5013603d42c2400984de02ec39e800901ed02ee02480bb0882030625580b28013026c0528009019502ee3cf8508801300243e140a581ee02ec06b80c1013609bc0248673055602cc0d180a48183173c1ad808789ea021a05dc0a5009209bc339892d055602ce27f80af80b6116405780bb002602cc14e8a34816702ec52f80af019a14a4514835b016502ee52f80bb019a51d43f78c0f2152299202dc0cd00660304054805a818302bc19c80f7019a297c52d946d0fea1ca46e68a348177033430d8a608167173c04340af949229740668099890e03da04ac033016a035203bc0cb00da0fe404a40698b8e021a02ec0030115014e3ca87fb083101360098021212d00ce0198335064601340298055938a06aa029c28d005203da026c333066a014a019c3350021005e82a80328023013403480c100c601540838011009a031c029862105120324337805d0132005a034c069002e01760c5805c80d3013406380c900ee01a430e850f098e015448080c080ef013406380770166131c05884411ffa02ec4c180c080ef086c02ec04d020901462d68076809b0324089811700aa03740288329000e16b402688f10ff21d2c36580af00ba2732057c3ff01ee0aac2e880af07e6371468c80a916d23ff467d8a11046a08cc207840d1aca528c6d884f7160214848208dc8822f03dc02a832911e21fbc3fc90b30d96045c3a583fe822f13ec33985cf09f2097400b83ed0f9626fc3d089f8822b0ca489084170d4e1cfc3c9832a8227015405ec07f01f5016e0cc8efe80ab03dc4da80bd0226016c4dc89b309f60152089c9b301ee044c08a84271371045605e89b50c361efc5ce41138226016c2374113936a26944d580f700b626e405e8115002e016c27c89b880b726d431e80bd0c360a6c4d9405580b6015402d811300a63ff406489bf0c3616b44f9923523761f1a02dc11300a6032430d94750fde42cc1948243083e269408a816b002e016c4d341138532044a05ad0890d921062043c02106de1ac2009c6530026003202bd17926d1004e00986ad00ae186c313943106ed015e35680130ca6182402b80fb28ea1fbc859821528620c8403881490875015e356801300ae18ec30484c72862122c7f3866306464a32009c08709f61ab435580570ca2045c08e80030626046c06380b5018202cc1f78012823b1824014411b8006031c05a80c101660ffc29a8c4d0b4d045e35686090eed021e35080570ca6066404380c481fb0d74a188000817f000c10c40578ca6015c05f8ed901ad02fe329805701fa000405f40fd8ca6035c02bc6510ca617e407e85f100ae0ccc08b80f714fa29e4594863f0fea395c53b41178ca603f402b8333042a18241ae84fb0002278419089bd13d6496c0a483ef23b9015e02b8a3681fb19443298609067245a440c8117286200a435180fd13ce06640fb4117866a045a08cc021000d045ea1883390d46001a08ac45720f21e3c3be818d254a169c1aa4113820e0ccc05e410d80ea2e2c5d38bb50c461f3a061c28b00e900fe19a83270185002e005803e8217002c8bb405180160142004c00b001100660058018820f002c46f410580161b3a081c00b071103f6005837081eb002c08940f380161122078c00b0bc503be00588c481d3002c19640e7801611f2072c00b1981038e005863681c3002ca1d40df8016504a06ec00b0d7103660058af081af002c53f40d180162b9a066c00b14c5032e0058a32818f002c50f40c580162aaa061c00b1755030600589fa817f002c4f640bd801626da05dc00b13b902d60058a168167002c4e540b18016286a054c00b09e502960058a88813f002c539409d80162aba04dc00b14b102560058aa28123002c57d408f80162b52046c00b18fd02260058c148107002c674407580162f5a037c00b193d01b60058a4480d7002c54d40698016283a032c00b1795018e00583408093002c5534047810203ea016ca4115be2a5a010c00b0d79007e005834d0949004e211877f0b4d003e12381a7041d002e00580030016007c0cc80010b26002c00f8199000202ac5b7800f25e2136c0e08049033e1604009802101f6011c016832717322e9c283892b0c3e1e740b18436805b00b45cc915509f62e2a023c1990002067c9788082804300040108015008e0c9c5db8ba11762190422885691b7601ba023cfad008e106c2208d951f4d011e27d8bfb0ad22fe2010c021064e00b60a781751d6d00860008299004213ec5c38b83171a01b45c04021a2aa24b45c740138016007c0cc8001033e2dbc97881c1001e163401680130042106c2208d95016a24b40d18ba8805b214c04d81a30043) (ReplayFast.packedGroup 6 0x1b34108837b04ea08da008c3690be603c40088bc3175e002409c800f154213dc5c240118be603c4197805c801b0044005c00b00e20084006800b05ea122c77b8175030205fc055927d1f12389c02f824100722da41198df0801b0164005c9c50013003c004800d001600140098a470c4e00cc10587f50e524ac40d78773155a4f2c98b912b14ea2a742ac8530802716d400485ad00660ec4040400b80420024005800d801a004c52b800d0026002400785ad0c3648543fa87732256209c2ac848d14a1004e004803306720462006c009001a004c1a292310e8e026400492251471004e004800d00260d14145919b05fe01cc07b40139ffa0034004828b068a0bfc01980f7002616bc8ce807f07e1004e17f800900c2466a006c0090c4a186c53880090c4617a417f8033001a2a0c07b8061066d00367fe800d0013003c009806b001202140624013802e2b7c03680f70662004c3948dcd013e18d472b80c480270674004400b80c6002a006c61b0c4e0dda002c04d095600141ff800d06d2003c019801301fa02ca009c5ad08821fc2006c0050122001406c808f0d2a003c49680d109f20022002c02100260074120800d06ba042c002821f05ea122c0ec8f891e86092c713809b1ded0016006835d0032090400980270216054c03d815102ea3c9c70b8f0d01520924053800505264e84119822f0075003600680130d2a006a006c0190019004e00e800f00320904009804104f2001492a891505ea122c77b401d851a0ce400380290139006e00785b90012011c059861b088209e400d4019831601c427c828d00320e2a00dc03308e9005e0778008802b0d0c1dd400f801e005c27c800f002e03ec00a8001143a000402480770fde303c9b185830035005600a80490066037419c8006802b003c00b8767009220dc19a84f7002a012420a83051715006e00a8049211e13dc4e3401780920054033801b14aa005c07b401b801e012400a806700360d0c04a8aa90ca6014c366801d14de116414e835b1482081c517401b8092005405a880100a61cd400e8a6f08b2006c05784151552194c04380690b9e2a7c51781cb0c9a04541a58a55222a0a74520401b89ea2bfc554400f803629ec00780f714aa012400a8ab1065e00d2007c049002a006c53d800f1552419c31386230059003e00d8a7b0092005400e8a6f013a003c54b85af11e6030200dc025004603f4018802306ba13eca18800f003500c600e89d8804b005401184fb009200740088335002e04340128b98802f00c40a785e9002e13a201ac017088900960078bc6804700540248025143a000406e8033000e008c2d78623038e0ce45ec4025802a01241a680948047007462b800f19a5005600a8c6101f63234024861b00ce015c0114015950a005465080490066009457690a310021b240114025804a0d64a188100802b009400e801508b2194c14e8100804b05b427c8a848047007400a8049224e003c64b401d809202f4024803300460124312801d14aa2ed427d867d035a2e2a00ec023003a0524012835d002600d414683210b3e0084358403580020124312867d0fde42cc27d89f708a641e44e3402580462a1423280491432114c63787ef216641e402d90d909ea29ea011c01d02920124312867d0fde42cc6078035004a008c57f943308fd0096607802528fe000457f8a1c806b01243128a55176a2f64229907920ce2e2c27b8ba6804b097c5544023945e428c554401d80921894011867d0fde303c00e8aff194100760248a19003a2a12011c0490c4a519c33e401d89f246fc630401b8092014402589e9138e189c4fb91990091003e7fd91510746003c7fe801d037a006c22e8035006e0284209843f07d21134067802305f2054c53d8a5f150a2f5413740238046004200dd1510746011431a8495003a003c7fd8d2700ea00740229151074618d424a800f1ff6349c0de8ffd007a006c012403d806e00f40444025803a454400793ff21ce3ff41d18ffb1bbe0d2411d82350085008e00084fe803b003c1f980451ffa3fec8a881fd0c6a06f400e80790afe172415a80e9002202340378001004a020c02781090452055c9848022810718343078082803b3fec0de915103fa0e8c9ff801d02ae028407f408d8b7a0042037c6030ca208a404540459ffa01148a88ffb03fa01bc2bf85c9056a0222041d01b041e037469c406f808a3ff41d191511ff601e41f480ff021e40b4075808c808703a402140459ffa003c8a8863501060f7c022806f09fa01c40098010811b08d4115831f0111020e8a88ffb03fa15fc0de800f1ffa18d4041806f008a150c049808980e20042041d1511ff607f42bf80758ca213f2037c2470ce613f2022cffb037a0e8c088868b0089019e0198048808719cc045401b8b8e13f2007cffd001e11647fd915103fa0e8c31a801b092a04f402186090026195406e857f00f240b410a83212422056c77b40438746116431a801b092a24a433a915122ca00f410785df00f20a4c9cf85430125006e33a84591ff645440fe83a30c6a135c26c8d270036195401e820f0526010c03380932732028c2e480e7290634ec1888096801f45447fd863507463ff400784c101d203ec2ac84970091003e22c849500de19cc329800e80df01c43b3404980de02c4044808306fa01d425680488113)) (q (ReplayFast.packedGroup 2 0x1e9c31e8269048a00540a580f280170024000800702ea0604001920b01161aec82480e302760d3401540098332001e004800b000600840038011000a13e408180ad007e131c791401180060084003807100aa038c081872f003e0c9c419806505d60714009400b80160042009c0e3069a42a4786880906c6) (q (ReplayFast.packedGroup 1 0xc0039211000200140448007033200848da80ab00fa05ec08581d5005d000600580090002001c0ba81810006482c045817f0d7602ac03e810301c6) (ReplayFast.packedGroup 0 0xd001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32263 : (runProg 6 (evenMask 217) (s32263,get4 s32263 0) p32263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h27 h32 h46 h64 h78 h86 h91 h96 h102 h109 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u102 (R u86 Z2789 86) 102) 117)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32263 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3882,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1015 68),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1954 102),(R Z5733 u112 112),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2934 121),(R (R Z6880 u46 46) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z180 1),Z4258,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1211 86),(R (R (R Z5029 u15 15) u109 109) u112 112),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2176,(R Z5813 u120 120),Z2176,Z2176⟩,⟨(R Z3183 u46 46),(R Z7226 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z459,Z4614,Z459,Z459⟩,⟨Z1464,(R Z5303 u120 120),Z1464,Z1464⟩,⟨(R (R u111 (R Z2450 u109 109) 111) u112 112),Z6038,(R (R u111 (R Z2450 u109 109) 111) u112 112),(R (R u111 (R Z2450 u109 109) 111) u112 112)⟩,⟨Z3425,(R Z7451 u16 16),Z3425,Z3425⟩⟩,⟨⟨(R u111 Z741 111),(R Z4778 u78 78),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R u1 Z1663 1),Z5532,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6493,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3725,Z7699,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4016 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),(R (R Z4902 u78 78) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2001 u47 47),(R Z5754 u112 112),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2950 57),(R Z6978 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u102 (R u86 Z264 86) 102),Z4306,(R u102 (R u86 Z264 86) 102),(R u102 (R u86 Z264 86) 102)⟩,⟨Z1302,(R (R Z5048 u15 15) u124 124),Z1302,Z1302⟩,⟨(R Z2210 u47 47),(R (R Z5834 u109 109) u120 120),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u111 Z3243 111),(R Z7302 u16 16),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4666 u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1499,Z5339,Z1499,Z1499⟩,⟨Z2576,Z6129,Z2576,Z2576⟩,⟨Z3547,(R Z7481 u16 16),Z3547,Z3547⟩⟩,⟨⟨Z811,(R Z4797 u78 78),Z811,Z811⟩,⟨(R u102 Z1749 102),(R Z5551 u109 109),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u117 Z2747 117),Z6549,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3762,(R Z7740 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4058 u15 15),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,(R (R Z4948 u15 15) u120 120),Z1129,Z1129⟩,⟨Z2038,(R Z5772 u112 112),Z2038,Z2038⟩,⟨(R u57 Z3002 57),(R Z7071 u16 16),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4418,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1331,Z5224,Z1331,Z1331⟩,⟨Z2242,(R (R Z5850 u112 112) u124 124),Z2242,Z2242⟩,⟨Z3319,Z7381,Z3319,Z3319⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4711 u120 120) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5382 u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2639,(R Z6306 u16 16),Z2639,Z2639⟩,⟨Z3596,(R Z7584 u46 46),Z3596,Z3596⟩⟩,⟨⟨(R u86 Z903 86),(R (R Z4852 u78 78) u112 112),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1817,(R Z5570 u112 112),Z1817,Z1817⟩,⟨(R u53 Z2820 53),(R Z6694 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3806,(R (R Z7793 u46 46) u64 64),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4108 u15 15) u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1164,(R (R Z5009 u15 15) u124 124),Z1164,Z1164⟩,⟨(R u121 Z2125 121),(R (R Z5792 u109 109) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3074 u64 64),(R Z7136 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4562 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,Z5276,Z1394,Z1394⟩,⟨(R Z2292 u124 124),(R Z5867 u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3375,(R Z7424 u16 16),Z3375,Z3375⟩⟩,⟨⟨Z657,(R (R Z4742 u15 15) u78 78),Z657,Z657⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5400 u112 112) u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2671,Z6394,Z2671,Z2671⟩,⟨Z3647,(R Z7648 u46 46),Z3647,Z3647⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4868 u78 78) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),Z5708,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2884 u64 64),(R Z6788 u16 16),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1038 53),(R Z4889 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u102 Z1961 102),(R Z5737 u112 112),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u121 Z2938 121),Z6910,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4274,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),(R (R Z5034 u15 15) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2180,(R (R Z5817 u109 109) u112 112),Z2180,Z2180⟩,⟨Z3203,(R Z7247 u64 64),Z3203,Z3203⟩⟩,⟨⟨Z469,(R (R Z4622 u109 109) u112 112),Z469,Z469⟩,⟨Z1472,(R Z5310 u124 124),Z1472,Z1472⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),Z6058,(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3451,(R (R Z7457 u16 16) u46 46),Z3451,Z3451⟩⟩,⟨⟨(R u111 Z746 111),(R Z4782 u78 78),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u65 Z1698 65),Z5537,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2725 53),Z6506,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3732,(R Z7704 u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4024 u78 78) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1107 86),(R Z4926 u15 15),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u111 Z2008 111),Z5760,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2954 57),(R Z7000 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4382,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1315,(R (R Z5053 u15 15) u120 120),Z1315,Z1315⟩,⟨(R u111 Z2221 111),(R Z5838 u112 112),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u111 Z3247 111),(R Z7339 u46 46),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4683 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1504 32),(R Z5369 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2601,(R Z6166 u64 64),Z2601,Z2601⟩,⟨Z3566,(R (R Z7488 u16 16) u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z849 65),(R Z4817 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,(R Z5556 u124 124),Z1782,Z1782⟩,⟨(R (R u117 Z2752 117) u118 118),Z6562,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩,⟨Z3780,(R Z7758 u64 64),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4078 u15 15),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1137,(R Z4968 u15 15),Z1137,Z1137⟩,⟨(R Z2053 u38 38),Z5777,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7078 u16 16) u46 46),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4520,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1337,(R Z5232 u124 124),Z1337,Z1337⟩,⟨Z2249,(R Z5854 u124 124),Z2249,Z2249⟩,⟨Z3331,(R Z7391 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z599,(R Z4718 u120 120),Z599,Z599⟩,⟨(R u32 Z1557 32),(R Z5387 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2648,(R Z6318 u16 16),Z2648,Z2648⟩,⟨Z3616,(R Z7601 u46 46),Z3616,Z3616⟩⟩,⟨⟨Z917,(R (R Z4856 u78 78) u124 124),Z917,Z917⟩,⟨(R u4 Z1827 4),(R Z5574 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2844 117),(R Z6712 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3828,(R Z7826 u64 64),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4116 u15 15),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1176,(R (R Z5013 u15 15) u109 109),Z1176,Z1176⟩,⟨Z2145,(R Z5796 u112 112),Z2145,Z2145⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7154 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4570,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 (R u27 Z1399 27) 32),Z5284,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z5871 u120 120),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3384,(R (R Z7433 u16 16) u64 64),Z3384,Z3384⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z4746 u15 15) u78 78),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5404 u120 120),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2677,Z6406,Z2677,Z2677⟩,⟨Z3683,(R Z7659 u64 64),Z3683,Z3683⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4872 u78 78) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),(R Z5714 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2917 57),(R Z6825 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3982 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4893 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5744 u124 124),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u121 Z2942 121),(R Z6934 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4284 u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1271 121),(R (R Z5040 u15 15) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2184,(R (R Z5821 u109 109) u112 112),Z2184,Z2184⟩,⟨(R Z3208 u118 118),(R Z7277 u64 64),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4636 u109 109) u120 120),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1479,Z5330,Z1479,Z1479⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6078,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3489,(R Z7468 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R u111 Z751 111),(R Z4789 u78 78),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1712,(R Z5543 u109 109),Z1712,Z1712⟩,⟨(R u53 Z2731 53),(R Z6518 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3738,(R Z7717 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4036 u78 78) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1114 86),(R (R Z4934 u15 15) u124 124),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u111 Z2012 111),(R (R Z5764 u109 109) u120 120),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u121 Z2978 121),(R Z7021 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z328,Z4398,Z328,Z328⟩,⟨Z1320,Z5194,Z1320,Z1320⟩,⟨Z2225,(R Z5842 u112 112),Z2225,Z2225⟩,⟨Z3259,(R Z7349 u46 46),Z3259,Z3259⟩⟩,⟨⟨(R u4 Z566 4),(R Z4693 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1512 32),Z5373,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2608 u118 118),Z6226,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3575,(R Z7521 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R Z885 u22 22),(R Z4821 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1799,(R Z5560 u109 109),Z1799,Z1799⟩,⟨Z2806,(R Z6628 u64 64),Z2806,Z2806⟩,⟨Z3787,(R (R Z7765 u46 46) u64 64),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4088 u15 15),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1154,(R Z4973 u15 15),Z1154,Z1154⟩,⟨(R u57 Z2086 57),Z5782,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3036 121),(R Z7117 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4538 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u27 Z1344 27),(R Z5261 u112 112),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2266,(R Z5858 u120 120),Z2266,Z2266⟩,⟨Z3351,(R Z7401 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z637,(R Z4726 u124 124),Z637,Z637⟩,⟨(R u27 Z1564 27),(R Z5391 u109 109),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2660,(R (R Z6334 u16 16) u46 46),Z2660,Z2660⟩,⟨Z3633,(R Z7632 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4860 u78 78) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1834 4),Z5579,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2848 117),(R Z6733 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3835,(R Z7836 u64 64),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4198,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1180,(R (R Z5018 u15 15) u124 124),Z1180,Z1180⟩,⟨(R Z2161 u46 46),(R Z5800 u112 112),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7172 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4582,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1409,(R Z5290 u109 109),Z1409,Z1409⟩,⟨(R u102 Z2391 102),Z5954,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3412,(R Z7439 u16 16),Z3412,Z3412⟩⟩,⟨⟨Z733,(R (R Z4750 u15 15) u78 78),Z733,Z733⟩,⟨(R u32 Z1617 32),Z5410,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2684,(R Z6446 u64 64),Z2684,Z2684⟩,⟨Z3708,(R Z7677 u64 64),Z3708,Z3708⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1888 53),Z5720,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2922 57),(R Z6838 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3994 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z5750 u124 124),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨Z2946,(R Z6958 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z228,(R Z4298 u120 120),Z228,Z228⟩,⟨Z1288,(R (R Z5044 u15 15) u124 124),Z1288,Z1288⟩,⟨Z2188,(R Z5826 u109 109),Z2188,Z2188⟩,⟨(R Z3233 u64 64),(R Z7295 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4650 u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1495,Z5335,Z1495,Z1495⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6100 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3496,(R (R Z7475 u16 16) u46 46),Z3496,Z3496⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4793 u78 78),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R Z1738 u38 38),(R Z5547 u120 120),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u53 Z2736 53),Z6533,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3758,(R Z7726 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4044 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R u86 Z1125 86) u118 118),(R (R Z4944 u15 15) u109 109),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨(R u111 Z2021 111),(R Z5768 u112 112),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u121 Z2982 121),(R Z7038 u16 16),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z333,(R Z4410 u124 124),Z333,Z333⟩,⟨Z1327,(R Z5201 u112 112),Z1327,Z1327⟩,⟨(R u111 Z2233 111),(R Z5846 u112 112),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7361 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4698 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u86 Z1531 86),Z5377,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2613,(R Z6292 u64 64),Z2613,Z2613⟩,⟨Z3591,Z7568,Z3591,Z3591⟩⟩,⟨⟨(R Z890 u22 22),(R Z4825 u78 78),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1813,(R Z5566 u112 112),Z1813,Z1813⟩,⟨(R u53 Z2810 53),(R Z6674 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3799,Z7782,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4096 u15 15) u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1160,(R Z4977 u15 15),Z1160,Z1160⟩,⟨(R u121 Z2112 121),(R Z5786 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3060,Z7126,Z3060,Z3060⟩⟩,⟨⟨(R u68 Z378 68),Z4546,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u27 Z1355 27),(R Z5270 u112 112),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2272,(R (R Z5863 u120 120) u124 124),Z2272,Z2272⟩,⟨Z3357,(R Z7418 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4735 u15 15) u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1593,(R Z5396 u109 109),Z1593,Z1593⟩,⟨Z2666,Z6358,Z2666,Z2666⟩,⟨Z3641,Z7644,Z3641,Z3641⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4864 u78 78) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1848 68),(R Z5583 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2878,(R Z6781 u16 16),Z2878,Z2878⟩,⟨Z3841,(R (R Z7851 u46 46) u64 64),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4230,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1191 32),(R Z5024 u15 15),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2169,(R Z5808 u124 124),Z2169,Z2169⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7198 u16 16) u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z436,Z4598,Z436,Z436⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5295 u112 112) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u111 Z2446 111),(R Z6014 u46 46),(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3418,(R Z7444 u16 16),Z3418,Z3418⟩⟩,⟨⟨Z737,(R Z4774 u78 78),Z737,Z737⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5414 u120 120),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6456,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3715,(R Z7687 u64 64),Z3715,Z3715⟩⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),(R Z5726 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2930 121),(R Z6855 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1955 102),(R (R Z5734 u112 112) u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2935 121),(R Z6883 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z186 1),Z4260,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5030 u15 15) u109 109),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2177,(R Z5814 u124 124),Z2177,Z2177⟩,⟨Z3196,Z7228,Z3196,Z3196⟩⟩,⟨⟨Z461,Z4616,Z461,Z461⟩,⟨Z1469,(R (R Z5307 u120 120) u124 124),Z1469,Z1469⟩,⟨(R (R u111 (R Z2451 u109 109) 111) u112 112),(R Z6042 u16 16),(R (R u111 (R Z2451 u109 109) 111) u112 112),(R (R u111 (R Z2451 u109 109) 111) u112 112)⟩,⟨Z3427,(R (R Z7452 u16 16) u64 64),Z3427,Z3427⟩⟩,⟨⟨Z743,(R Z4779 u78 78),Z743,Z743⟩,⟨(R u1 Z1666 1),Z5533,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u53 Z2721 53),Z6494,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3726,Z7700,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4018 u78 78) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1103 86),(R Z4903 u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z2003 u47 47),Z5755,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2951 57),(R Z6981 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u102 (R u86 Z270 86) 102),Z4307,(R u102 (R u86 Z270 86) 102),(R u102 (R u86 Z270 86) 102)⟩,⟨Z1305,(R Z5049 u15 15),Z1305,Z1305⟩,⟨(R Z2212 u47 47),(R (R Z5835 u109 109) u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3244,(R (R Z7303 u16 16) u46 46),Z3244,Z3244⟩⟩,⟨⟨(R Z544 u91 91),Z4674,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1500,Z5363,Z1500,Z1500⟩,⟨Z2581,Z6130,Z2581,Z2581⟩,⟨Z3550,(R (R Z7482 u16 16) u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z814 1),(R Z4798 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1755 102),(R Z5552 u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u117 Z2748 117),Z6550,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3763,(R Z7747 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4060 u15 15),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1132,(R (R Z4949 u15 15) u124 124),Z1132,Z1132⟩,⟨Z2047,(R Z5773 u112 112),Z2047,Z2047⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7072 u16 16),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4420,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1334,Z5225,Z1334,Z1334⟩,⟨Z2243,(R (R Z5851 u112 112) u124 124),Z2243,Z2243⟩,⟨Z3322,(R Z7384 u46 46),Z3322,Z3322⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4712 u120 120) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1553,(R Z5383 u112 112),Z1553,Z1553⟩,⟨Z2645,(R Z6309 u16 16),Z2645,Z2645⟩,⟨Z3613,(R Z7587 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z905,(R Z4853 u78 78),Z905,Z905⟩,⟨Z1818,(R Z5571 u112 112),Z1818,Z1818⟩,⟨(R u53 Z2821 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3823,(R Z7796 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4110 u15 15) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1165,(R Z5010 u15 15),Z1165,Z1165⟩,⟨(R Z2131 u109 109),(R (R Z5793 u109 109) u124 124),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z3075 u64 64),Z7139,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4564 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R Z5278 u112 112),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R (R Z2293 u112 112) u124 124),Z5868,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3376,(R Z7425 u16 16),Z3376,Z3376⟩⟩,⟨⟨Z658,(R (R (R Z4743 u15 15) u78 78) u109 109),Z658,Z658⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5401 u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2672,(R Z6398 u64 64),Z2672,Z2672⟩,⟨Z3649,Z7650,Z3649,Z3649⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4869 u78 78) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),(R Z5709 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2885 u64 64),(R (R Z6789 u16 16) u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3963 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1039 53),(R (R Z4890 u78 78) u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u102 Z1963 102),Z5738,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2939 121),(R Z6916 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4277,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5037 u15 15) u112 112),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2181,(R (R Z5818 u109 109) u112 112),Z2181,Z2181⟩,⟨(R Z3205 u118 118),(R Z7256 u64 64),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z476,(R (R Z4623 u109 109) u112 112),Z476,Z476⟩,⟨Z1473,(R Z5311 u124 124),Z1473,Z1473⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),Z6061,(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,⟨Z3456,(R Z7459 u16 16),Z3456,Z3456⟩⟩,⟨⟨(R u111 Z747 111),(R Z4783 u78 78),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u65 Z1700 65),(R Z5538 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2726 53),Z6510,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3733,(R Z7708 u46 46),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4028 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1108 86),(R Z4927 u15 15),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2009,(R (R Z5761 u109 109) u112 112),Z2009,Z2009⟩,⟨(R u57 Z2955 57),(R Z7005 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z306 u15 15),Z4384,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1316,(R (R Z5054 u15 15) u124 124),Z1316,Z1316⟩,⟨(R u111 Z2222 111),(R (R Z5839 u112 112) u120 120),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u111 Z3254 111),(R Z7342 u64 64),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u4 Z555 4),Z4686,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1506,(R Z5370 u124 124),Z1506,Z1506⟩,⟨Z2602,(R Z6174 u16 16),Z2602,Z2602⟩,⟨Z3570,Z7502,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4818 u78 78) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z5557,Z1787,Z1787⟩,⟨(R u53 Z2754 53),(R Z6568 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3782,(R Z7759 u46 46),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4080 u15 15),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1146,(R Z4969 u15 15),Z1146,Z1146⟩,⟨(R u102 Z2060 102),Z5778,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u57 Z3013 57),(R (R Z7081 u16 16) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4522 u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1338,Z5233,Z1338,Z1338⟩,⟨Z2254,Z5855,Z2254,Z2254⟩,⟨Z3337,(R (R Z7394 u46 46) u64 64),Z3337,Z3337⟩⟩,⟨⟨Z605,(R Z4720 u120 120),Z605,Z605⟩,⟨(R u32 (R u27 Z1558 27) 32),Z5388,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2649,(R Z6322 u16 16),Z2649,Z2649⟩,⟨Z3619,(R Z7604 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u27 Z935 27),(R Z4857 u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u4 Z1828 4),Z5575,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2845 117),(R Z6716 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3829,(R (R Z7829 u46 46) u64 64),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4118 u15 15),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1177,(R (R Z5014 u15 15) u112 112),Z1177,Z1177⟩,⟨Z2151,(R Z5797 u112 112),Z2151,Z2151⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7159 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4574 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 (R u27 Z1401 27) 32),(R (R Z5285 u109 109) u112 112),(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5872 u124 124),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3385,(R Z7434 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R (R Z4747 u15 15) u78 78) u120 120),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u32 Z1607 32),(R Z5405 u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2678,Z6409,Z2678,Z2678⟩,⟨Z3684,Z7662,Z3684,Z3684⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4873 u78 78) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),Z5716,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2918 57),(R Z6828 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3984 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4894 u78 78) u120 120),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R (R u102 Z1973 102) u118 118),(R (R Z5747 u120 120) u124 124),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u121 Z2943 121),(R Z6935 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4288 u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1279 121),(R (R Z5041 u15 15) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2185,(R (R Z5822 u109 109) u112 112),Z2185,Z2185⟩,⟨(R Z3209 u118 118),(R Z7282 u64 64),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4638 u109 109) u124 124),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1481,Z5331,Z1481,Z1481⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6086 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3491,(R Z7469 u16 16),Z3491,Z3491⟩⟩,⟨⟨Z752,(R Z4790 u78 78),Z752,Z752⟩,⟨(R Z1734 u38 38),(R Z5544 u112 112),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u53 Z2732 53),Z6526,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3739,(R Z7719 u46 46),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4038 u78 78) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1116 86),(R Z4935 u15 15),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u111 Z2014 111),(R (R Z5765 u109 109) u124 124),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u121 Z2979 121),(R Z7030 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z329,Z4400,Z329,Z329⟩,⟨Z1322,Z5198,Z1322,Z1322⟩,⟨(R u111 Z2226 111),(R (R Z5843 u112 112) u120 120),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R Z7352 u64 64),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4694 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1513 32),(R Z5374 u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2609 u118 118),(R Z6230 u64 64),(R Z2609 u118 118),(R Z2609 u118 118)⟩,⟨Z3577,(R Z7530 u64 64),Z3577,Z3577⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4822 u78 78) u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1803,(R Z5561 u109 109),Z1803,Z1803⟩,⟨(R u53 Z2807 53),Z6646,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3789,(R Z7768 u64 64),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4090 u15 15) u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1156,(R Z4974 u15 15),Z1156,Z1156⟩,⟨(R u57 Z2089 57),(R (R Z5783 u120 120) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3037 121),Z7118,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4540 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u27 Z1346 27),(R Z5265 u124 124),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2267,(R Z5859 u120 120),Z2267,Z2267⟩,⟨Z3352,(R Z7409 u16 16),Z3352,Z3352⟩⟩,⟨⟨Z639,Z4730,Z639,Z639⟩,⟨(R u27 Z1566 27),(R (R Z5393 u109 109) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2661,(R Z6342 u16 16),Z2661,Z2661⟩,⟨Z3635,Z7633,Z3635,Z3635⟩⟩,⟨⟨Z966,(R (R Z4861 u78 78) u112 112),Z966,Z966⟩,⟨(R u4 Z1836 4),Z5580,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2857 u120 120),Z6734,(R Z2857 u120 120),(R Z2857 u120 120)⟩,⟨Z3837,(R (R Z7839 u46 46) u64 64),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4212,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1181,(R Z5019 u15 15),Z1181,Z1181⟩,⟨Z2163,(R Z5801 u112 112),Z2163,Z2163⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7173 u16 16),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4586,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5291 u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z5970 u16 16),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3413,(R (R Z7440 u16 16) u46 46),Z3413,Z3413⟩⟩,⟨⟨Z734,(R Z4768 u78 78),Z734,Z734⟩,⟨(R u32 (R Z1627 u16 16) 32),Z5411,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨Z2689,Z6450,Z2689,Z2689⟩,⟨Z3710,(R Z7678 u46 46),Z3710,Z3710⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4877 u78 78) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z5722 u124 124),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u57 Z2927 57),Z6843,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3996 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1064 117),(R (R Z4899 u78 78) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1977,(R Z5751 u124 124),Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z6967 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z250 u38 38),(R Z4302 u124 124),(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1296,(R Z5045 u15 15),Z1296,Z1296⟩,⟨Z2189,(R (R Z5828 u109 109) u120 120),Z2189,Z2189⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7296 u16 16),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z532,(R (R Z4662 u112 112) u124 124),Z532,Z532⟩,⟨Z1496,(R Z5336 u120 120),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6110 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3498,(R Z7477 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4794 u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u102 Z1739 102),(R Z5548 u124 124),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u117 Z2742 117),Z6537,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3759,(R (R Z7729 u46 46) u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4046 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R u86 Z1126 86) u118 118),(R (R Z4945 u15 15) u112 112),(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R u111 Z2023 111),(R Z5769 u112 112),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2999,(R Z7053 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z334,(R Z4412 u124 124),Z334,Z334⟩,⟨Z1328,(R Z5204 u120 120),Z1328,Z1328⟩,⟨(R u111 Z2234 111),(R (R (R Z5847 u112 112) u120 120) u124 124),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R Z7366 u46 46),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z583 68),Z4702,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1533,(R Z5378 u120 120),Z1533,Z1533⟩,⟨Z2623,(R Z6294 u16 16),Z2623,Z2623⟩,⟨Z3593,(R Z7574 u46 46),Z3593,Z3593⟩⟩,⟨⟨(R u86 Z895 86),(R Z4849 u78 78),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1814,(R Z5567 u112 112),Z1814,Z1814⟩,⟨(R u53 Z2817 53),Z6683,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3800,(R Z7787 u46 46),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4098 u15 15),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1161,(R Z5002 u15 15),Z1161,Z1161⟩,⟨(R u121 Z2117 121),(R Z5787 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3067,(R Z7127 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u68 Z379 68),Z4548,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u27 Z1358 27),Z5271,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z5864 u120 120),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3359,(R Z7421 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4737 u15 15) u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1594,(R Z5397 u112 112),Z1594,Z1594⟩,⟨Z2667,Z6361,Z2667,Z2667⟩,⟨Z3642,Z7645,Z3642,Z3642⟩⟩,⟨⟨Z970,(R (R Z4865 u78 78) u124 124),Z970,Z970⟩,⟨(R u68 Z1851 68),(R Z5584 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2880 u64 64),(R Z6782 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4238 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1202 32),(R (R Z5025 u15 15) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2173,Z5810,Z2173,Z2173⟩,⟨(R Z3180 u64 64),(R Z7200 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z440,(R Z4606 u120 120),Z440,Z440⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5296 u112 112),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2447 111),(R Z6028 u64 64),(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3420,(R Z7447 u16 16),Z3420,Z3420⟩⟩,⟨⟨(R u111 Z738 111),(R Z4775 u78 78),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5415 u124 124),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R Z2715 u120 120),Z6466,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3716,Z7688,Z3716,Z3716⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z4881 u78 78) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),(R (R Z5729 u109 109) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2931 121),(R Z6865 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3884,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R (R Z4887 u78 78) u112 112),Z1023,Z1023⟩,⟨(R u102 Z1957 102),(R (R Z5735 u112 112) u124 124),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2936 121),(R Z6897 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z202 65),Z4270,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1235,(R (R (R Z5032 u15 15) u109 109) u120 120),Z1235,Z1235⟩,⟨Z2178,(R Z5815 u124 124),Z2178,Z2178⟩,⟨Z3197,(R Z7237 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z462,Z4620,Z462,Z462⟩,⟨Z1470,(R Z5308 u120 120),Z1470,Z1470⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6050,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3428,(R Z7455 u16 16),Z3428,Z3428⟩⟩,⟨⟨(R u111 Z744 111),(R (R Z4780 u78 78) u120 120),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u65 Z1689 65),(R Z5535 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2722 53),Z6497,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3727,(R Z7701 u46 46),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4020 u78 78) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1104 86),(R Z4921 u15 15),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2004,(R Z5757 u120 120),Z2004,Z2004⟩,⟨(R u57 Z2952 57),(R Z6988 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z281,Z4310,Z281,Z281⟩,⟨Z1310,(R (R (R Z5051 u15 15) u120 120) u124 124),Z1310,Z1310⟩,⟨(R u111 Z2216 111),(R (R Z5836 u109 109) u124 124),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u111 Z3245 111),(R (R Z7306 u16 16) u64 64),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z546,(R Z4678 u120 120),Z546,Z546⟩,⟨(R u32 Z1501 32),Z5364,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2582,(R Z6154 u46 46),Z2582,Z2582⟩,⟨Z3563,(R (R Z7484 u16 16) u46 46),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z840 65),(R Z4815 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,Z5554,Z1762,Z1762⟩,⟨(R u117 Z2749 117),(R Z6553 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3776,(R Z7753 u64 64),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4066 u15 15),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,(R Z4950 u15 15),Z1134,Z1134⟩,⟨Z2050,Z5774,Z2050,Z2050⟩,⟨(R u57 Z3010 57),(R Z7076 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4514,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1335,(R Z5228 u112 112),Z1335,Z1335⟩,⟨Z2245,(R Z5852 u112 112),Z2245,Z2245⟩,⟨Z3323,Z7386,Z3323,Z3323⟩⟩,⟨⟨(R u68 Z592 68),(R Z4714 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z5385,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2646,(R Z6310 u16 16),Z2646,Z2646⟩,⟨Z3614,Z7595,Z3614,Z3614⟩⟩,⟨⟨(R u86 Z908 86),(R Z4854 u78 78),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1822 4),Z5572,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2822 53),(R (R Z6700 u46 46) u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3826,(R Z7817 u64 64),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4112 u15 15) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1172,(R Z5011 u15 15),Z1172,Z1172⟩,⟨Z2136,(R Z5794 u109 109),Z2136,Z2136⟩,⟨(R Z3077 u64 64),(R Z7141 u46 46),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4566,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u27 Z1396 27),(R Z5281 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z5869 u120 120) u124 124),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3380,(R Z7428 u16 16),Z3380,Z3380⟩⟩,⟨⟨Z660,(R (R (R Z4744 u15 15) u78 78) u112 112),Z660,Z660⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5402 u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2673,(R Z6400 u64 64),Z2673,Z2673⟩,⟨Z3651,(R Z7651 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u4 Z982 4),(R Z4870 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),(R Z5710 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2914 57),(R (R Z6792 u16 16) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3974 u15 15) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1041 53),(R (R Z4891 u78 78) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u102 Z1965 102),(R Z5740 u124 124),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u121 Z2940 121),(R Z6928 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4279,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5038 u15 15) u112 112) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2182,(R (R (R Z5819 u109 109) u112 112) u120 120),Z2182,Z2182⟩,⟨(R Z3206 u118 118),(R Z7261 u46 46),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z482,(R Z4626 u109 109),Z482,Z482⟩,⟨Z1474,Z5312,Z1474,Z1474⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6066,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3458,(R (R Z7460 u16 16) u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u111 Z749 111),(R Z4785 u78 78),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u65 Z1703 65),(R Z5539 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2728 53),Z6513,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3735,(R Z7711 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4032 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1110 86),(R (R Z4930 u15 15) u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2010,(R Z5762 u109 109),Z2010,Z2010⟩,⟨(R u57 Z2956 57),(R Z7008 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z321,Z4388,Z321,Z321⟩,⟨Z1317,(R (R Z5055 u15 15) u124 124),Z1317,Z1317⟩,⟨Z2223,(R (R Z5840 u112 112) u124 124),Z2223,Z2223⟩,⟨(R u111 Z3256 111),Z7343,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u4 Z560 4),Z4690,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1507,Z5371,Z1507,Z1507⟩,⟨Z2606,Z6193,Z2606,Z2606⟩,⟨Z3572,(R Z7511 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z859,(R (R Z4819 u78 78) u112 112),Z859,Z859⟩,⟨Z1788,Z5558,Z1788,Z1788⟩,⟨(R u53 Z2755 53),Z6581,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3784,Z7761,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4082 u15 15),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1150,(R (R Z4971 u15 15) u109 109),Z1150,Z1150⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5779 u120 120),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7108,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4526 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1339,Z5234,Z1339,Z1339⟩,⟨Z2258,Z5856,Z2258,Z2258⟩,⟨Z3339,(R Z7397 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z606,(R Z4722 u124 124),Z606,Z606⟩,⟨(R u32 (R u27 Z1560 27) 32),Z5389,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2658,(R Z6326 u16 16),Z2658,Z2658⟩,⟨Z3620,(R Z7622 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z940,(R Z4858 u78 78),Z940,Z940⟩,⟨(R u4 Z1831 4),(R Z5577 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2846 117),(R Z6727 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3830,(R Z7832 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4120 u15 15),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1178,(R Z5015 u15 15),Z1178,Z1178⟩,⟨(R Z2157 u46 46),(R (R Z5798 u112 112) u120 120),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7162 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4578 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u27 Z1403 27),(R (R Z5288 u109 109) u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2320 u46 46),(R Z5895 u16 16),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3386,(R Z7435 u16 16),Z3386,Z3386⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R (R Z4748 u15 15) u78 78) u124 124),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u32 Z1608 32),(R Z5408 u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2679,Z6422,Z2679,Z2679⟩,⟨Z3691,(R Z7666 u64 64),Z3691,Z3691⟩⟩,⟨⟨(R u4 Z989 4),(R Z4874 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,(R Z5718 u112 112),Z1871,Z1871⟩,⟨(R u57 Z2920 57),Z6830,(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3986 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4895 u78 78) u124 124),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z5748 u120 120),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u121 Z2944 121),(R Z6940 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4290,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1280 121),(R Z5042 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2186,(R Z5823 u109 109),Z2186,Z2186⟩,⟨Z3211,(R (R Z7289 u46 46) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z492 u78 78),(R Z4642 u109 109),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1485,(R Z5332 u109 109),Z1485,Z1485⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6094,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3493,(R (R Z7473 u16 16) u64 64),Z3493,Z3493⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4791 u78 78) u109 109),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1735 u38 38),Z5545,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u53 Z2734 53),(R Z6529 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3741,(R Z7722 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4040 u78 78) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1119 86),(R Z4941 u15 15),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u111 Z2018 111),(R Z5766 u109 109),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u121 Z2980 121),(R (R Z7033 u46 46) u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z330,(R Z4406 u120 120),Z330,Z330⟩,⟨Z1325,Z5199,Z1325,Z1325⟩,⟨Z2230,(R (R Z5844 u112 112) u124 124),Z2230,Z2230⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7353,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4695 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1516 32),(R Z5375 u112 112),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2610,(R Z6234 u16 16),Z2610,Z2610⟩,⟨Z3579,(R Z7560 u64 64),Z3579,Z3579⟩⟩,⟨⟨Z888,(R (R Z4823 u78 78) u124 124),Z888,Z888⟩,⟨Z1805,(R (R Z5562 u109 109) u120 120),Z1805,Z1805⟩,⟨(R u53 Z2808 53),Z6666,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3793,Z7770,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4092 u15 15) u109 109),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1157,(R (R Z4975 u15 15) u120 120),Z1157,Z1157⟩,⟨(R u57 Z2091 57),(R Z5784 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3039 121),Z7119,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4542 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u27 Z1347 27),Z5266,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2268,(R Z5860 u124 124),Z2268,Z2268⟩,⟨Z3353,(R (R Z7410 u16 16) u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z646 u78 78),Z4732,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1568,(R (R Z5394 u109 109) u124 124),Z1568,Z1568⟩,⟨Z2663,(R (R Z6346 u16 16) u64 64),Z2663,Z2663⟩,⟨Z3637,(R Z7642 u64 64),Z3637,Z3637⟩⟩,⟨⟨(R Z967 u91 91),(R Z4862 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),(R (R Z5581 u120 120) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2872,(R Z6749 u16 16),Z2872,Z2872⟩,⟨Z3839,(R Z7844 u46 46),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4214,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1182,(R Z5020 u15 15),Z1182,Z1182⟩,⟨Z2164,Z5802,Z2164,Z2164⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7195 u16 16),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4590 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5292 u112 112),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2444 111),Z5989,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3415,(R Z7442 u16 16),Z3415,Z3415⟩⟩,⟨⟨(R u111 Z735 111),(R Z4770 u78 78),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5412 u120 120) u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2690,Z6453,Z2690,Z2690⟩,⟨Z3712,(R Z7681 u64 64),Z3712,Z3712⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4878 u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5724,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u57 Z2928 57),(R Z6847 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4008 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),(R (R Z4900 u78 78) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1984,Z5752,Z1984,Z1984⟩,⟨(R u57 Z2948 57),(R Z6970 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z251 u22 22) u38 38),(R Z4303 u124 124),(R (R Z251 u22 22) u38 38),(R (R Z251 u22 22) u38 38)⟩,⟨Z1299,(R Z5046 u15 15),Z1299,Z1299⟩,⟨Z2193,(R (R (R Z5832 u109 109) u120 120) u124 124),Z2193,Z2193⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7297 u16 16),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4663 u112 112) u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1497,(R Z5337 u124 124),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6114,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3505,(R (R Z7478 u16 16) u64 64),Z3505,Z3505⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4795 u78 78) u120 120),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u102 Z1743 102),Z5549,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u117 Z2744 117),Z6541,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3760,(R Z7732 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4048 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R u86 Z1127 86) u118 118),(R Z4946 u15 15),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨Z2026,(R (R Z5770 u112 112) u120 120),Z2026,Z2026⟩,⟨(R u57 Z3000 57),(R Z7068 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4414,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1329,Z5206,Z1329,Z1329⟩,⟨Z2235,(R (R Z5848 u112 112) u120 120),Z2235,Z2235⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R Z7369 u64 64),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4709 u120 120) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u86 Z1535 86),(R Z5379 u124 124),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2634,(R Z6298 u16 16),Z2634,Z2634⟩,⟨Z3594,Z7576,Z3594,Z3594⟩⟩,⟨⟨(R u86 Z897 86),(R Z4850 u78 78),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1815,(R (R Z5568 u112 112) u120 120),Z1815,Z1815⟩,⟨(R u53 Z2818 53),(R Z6685 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3801,Z7789,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4104 u15 15),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1162,(R (R Z5004 u15 15) u109 109),Z1162,Z1162⟩,⟨(R u121 Z2119 121),Z5788,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3072,Z7128,Z3072,Z3072⟩⟩,⟨⟨Z384,Z4552,Z384,Z384⟩,⟨(R u27 Z1363 27),(R Z5274 u124 124),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2290 u112 112),(R Z5865 u120 120),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3372,(R (R Z7422 u16 16) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4740 u15 15) u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1595,(R Z5398 u112 112),Z1595,Z1595⟩,⟨Z2668,Z6362,Z2668,Z2668⟩,⟨Z3644,Z7646,Z3644,Z3644⟩⟩,⟨⟨(R u4 Z973 4),(R Z4866 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),(R Z5585 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2881 u64 64),(R Z6783 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4242 u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1205 u22 22),(R (R Z5026 u15 15) u124 124),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2174,(R (R Z5811 u120 120) u124 124),Z2174,Z2174⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7201 u16 16) u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z453,(R Z4610 u124 124),Z453,Z453⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5297 u112 112),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R u111 (R Z2448 u109 109) 111) u112 112),Z6030,(R (R u111 (R Z2448 u109 109) 111) u112 112),(R (R u111 (R Z2448 u109 109) 111) u112 112)⟩,⟨Z3422,(R Z7448 u16 16),Z3422,Z3422⟩⟩,⟨⟨Z739,(R (R Z4776 u78 78) u109 109),Z739,Z739⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z5416 u124 124),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R Z2716 u124 124),Z6486,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3719,Z7692,Z3719,Z3719⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z4883 u78 78) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z1951 102),(R Z5730 u109 109),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z2932 121),(R Z6870 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3885,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1036 53),(R (R Z4888 u78 78) u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u102 Z1959 102),(R Z5736 u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2937 121),(R Z6900 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z206 65),Z4272,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z5033 u15 15) u109 109) u124 124),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2179,Z5816,Z2179,Z2179⟩,⟨Z3200,(R Z7244 u46 46),Z3200,Z3200⟩⟩,⟨⟨Z464,(R (R Z4621 u109 109) u112 112),Z464,Z464⟩,⟨Z1471,(R Z5309 u120 120),Z1471,Z1471⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),Z6054,(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3430,(R Z7456 u16 16),Z3430,Z3430⟩⟩,⟨⟨Z745,(R (R Z4781 u78 78) u124 124),Z745,Z745⟩,⟨(R u65 Z1692 65),Z5536,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2724 53),Z6502,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3729,Z7703,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4022 u78 78) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1105 86),(R Z4923 u15 15),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u111 Z2005 111),Z5759,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u57 Z2953 57),(R Z6991 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z302 u15 15),Z4380,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1311,(R (R Z5052 u15 15) u120 120),Z1311,Z1311⟩,⟨(R u111 Z2220 111),(R Z5837 u109 109),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3246,Z7333,Z3246,Z3246⟩⟩,⟨⟨(R u4 Z548 4),(R Z4682 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1503 32),(R Z5366 u112 112),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2600,Z6162,Z2600,Z2600⟩,⟨Z3564,(R (R (R Z7485 u16 16) u46 46) u64 64),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z845 65),(R Z4816 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z5555 u120 120),Z1765,Z1765⟩,⟨(R u117 Z2751 117),Z6561,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3778,Z7754,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4068 u15 15),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,(R Z4951 u15 15),Z1135,Z1135⟩,⟨(R Z2052 u38 38),(R Z5776 u124 124),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3011 57),(R Z7077 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4518,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1336,(R Z5231 u120 120),Z1336,Z1336⟩,⟨Z2248,(R Z5853 u120 120),Z2248,Z2248⟩,⟨Z3325,(R Z7387 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z595,(R Z4716 u120 120),Z595,Z595⟩,⟨(R u32 Z1555 32),(R Z5386 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2647,(R Z6314 u16 16),Z2647,Z2647⟩,⟨Z3615,(R Z7596 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z914,(R (R Z4855 u78 78) u120 120),Z914,Z914⟩,⟨(R u4 Z1825 4),(R Z5573 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2843 117),(R Z6710 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3827,(R Z7822 u64 64),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4114 u15 15),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1173,(R Z5012 u15 15),Z1173,Z1173⟩,⟨Z2140,(R Z5795 u109 109),Z2140,Z2140⟩,⟨(R Z3078 u64 64),(R Z7144 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4567,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u27 Z1398 27),Z5283,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z5870 u120 120) u124 124),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3382,(R (R Z7430 u16 16) u46 46),Z3382,Z3382⟩⟩,⟨⟨Z669,(R (R Z4745 u15 15) u78 78),Z669,Z669⟩,⟨(R Z1603 u96 96),Z5403,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2675,Z6402,Z2675,Z2675⟩,⟨Z3680,(R Z7656 u46 46),Z3680,Z3680⟩⟩,⟨⟨(R u4 Z984 4),(R Z4871 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),Z5711,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2916 57),Z6819,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3976 u15 15) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1043 53),(R Z4892 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u102 Z1968 102),(R Z5743 u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2941 121),Z6930,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4282 u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5039 u15 15) u112 112) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2183,(R (R (R Z5820 u109 109) u112 112) u124 124),Z2183,Z2183⟩,⟨Z3207,(R Z7264 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4634 u109 109) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1476,Z5329,Z1476,Z1476⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6074,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3488,(R (R Z7467 u16 16) u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u111 Z750 111),(R Z4788 u78 78),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1706,Z5542,Z1706,Z1706⟩,⟨(R u53 Z2729 53),(R Z6517 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3737,(R Z7714 u46 46),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4034 u78 78) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1113 86),(R (R Z4933 u15 15) u120 120),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u111 Z2011 111),(R Z5763 u109 109),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u121 Z2977 121),(R Z7015 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z327,(R Z4396 u112 112),Z327,Z327⟩,⟨Z1319,(R Z5056 u15 15),Z1319,Z1319⟩,⟨Z2224,(R Z5841 u112 112),Z2224,Z2224⟩,⟨(R u111 Z3257 111),Z7344,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u4 Z561 4),Z4692,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1510,Z5372,Z1510,Z1510⟩,⟨(R Z2607 u118 118),(R Z6218 u46 46),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3574,Z7513,Z3574,Z3574⟩⟩,⟨⟨Z864,(R Z4820 u78 78),Z864,Z864⟩,⟨Z1789,(R (R Z5559 u109 109) u112 112),Z1789,Z1789⟩,⟨(R u53 Z2758 53),(R Z6626 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3786,(R Z7762 u64 64),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4086 u15 15),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1151,(R (R Z4972 u15 15) u112 112),Z1151,Z1151⟩,⟨Z2083,(R Z5780 u124 124),Z2083,Z2083⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7114 u46 46),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4530,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1340,Z5258,Z1340,Z1340⟩,⟨Z2264,(R (R Z5857 u120 120) u124 124),Z2264,Z2264⟩,⟨Z3341,(R Z7400 u16 16),Z3341,Z3341⟩⟩,⟨⟨Z609,(R Z4724 u124 124),Z609,Z609⟩,⟨(R u32 Z1562 32),(R (R Z5390 u109 109) u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2659,(R Z6330 u16 16),Z2659,Z2659⟩,⟨Z3632,(R (R Z7629 u46 46) u64 64),Z3632,Z3632⟩⟩,⟨⟨Z956,(R Z4859 u78 78),Z956,Z956⟩,⟨(R u4 Z1833 4),(R Z5578 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2847 117),(R Z6730 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3833,(R Z7833 u46 46),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4190,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1179,(R (R Z5017 u15 15) u120 120),Z1179,Z1179⟩,⟨(R Z2159 u46 46),(R (R Z5799 u112 112) u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7169 u46 46) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4579 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1407 32),(R (R Z5289 u109 109) u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2321 u47 47),Z5914,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3390,(R Z7438 u16 16),Z3390,Z3390⟩⟩,⟨⟨Z732,(R (R Z4749 u15 15) u78 78),Z732,Z732⟩,⟨(R u32 Z1611 32),(R Z5409 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2680,Z6442,Z2680,Z2680⟩,⟨Z3707,(R Z7672 u64 64),Z3707,Z3707⟩⟩,⟨⟨(R u4 Z990 4),(R Z4875 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1885 53),Z5719,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2921 57),(R Z6835 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3988 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4896 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5749 u120 120),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2945 121),(R (R Z6945 u16 16) u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z225,Z4291,Z225,Z225⟩,⟨(R Z1282 u91 91),(R (R Z5043 u15 15) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2187,(R (R Z5824 u109 109) u120 120),Z2187,Z2187⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7292 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z493,(R Z4644 u109 109),Z493,Z493⟩,⟨Z1487,(R Z5333 u112 112),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6098 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3495,(R Z7474 u16 16),Z3495,Z3495⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4792 u78 78) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1736,Z5546,Z1736,Z1736⟩,⟨(R u53 Z2735 53),(R Z6530 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3756,(R Z7723 u46 46),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4042 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R u86 Z1124 86) u118 118),(R Z4943 u15 15),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨(R u111 Z2020 111),(R Z5767 u109 109),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u121 Z2981 121),(R Z7036 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z332,(R Z4408 u120 120),Z332,Z332⟩,⟨Z1326,(R Z5200 u109 109),Z1326,Z1326⟩,⟨(R u111 Z2232 111),(R Z5845 u112 112),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7357,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4696 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1519,Z5376,Z1519,Z1519⟩,⟨(R Z2611 u118 118),Z6253,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3589,(R Z7566 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R Z889 u22 22),(R Z4824 u78 78),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1808,(R (R Z5563 u109 109) u124 124),Z1808,Z1808⟩,⟨(R u53 Z2809 53),(R Z6670 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3797,Z7776,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4094 u15 15) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1158,(R (R Z4976 u15 15) u124 124),Z1158,Z1158⟩,⟨(R u57 Z2095 57),(R Z5785 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7124 u46 46),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4544 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u27 Z1349 27),(R Z5269 u109 109),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2270,(R Z5861 u124 124),Z2270,Z2270⟩,⟨Z3355,(R Z7412 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4734 u15 15) u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u27 Z1571 27),(R Z5395 u109 109),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2665,(R (R Z6348 u16 16) u64 64),Z2665,Z2665⟩,⟨Z3639,Z7643,Z3639,Z3639⟩⟩,⟨⟨(R Z968 u91 91),(R Z4863 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1838 4),(R Z5582 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2875,(R Z6764 u16 16),Z2875,Z2875⟩,⟨Z3840,(R (R Z7845 u46 46) u64 64),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4222 u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1187 32),(R Z5023 u15 15),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2166,(R Z5804 u124 124),Z2166,Z2166⟩,⟨Z3158,(R Z7197 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z431 65),(R Z4594 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5294 u112 112) u120 120),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2445 111),Z6010,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3417,(R (R Z7443 u16 16) u64 64),Z3417,Z3417⟩⟩,⟨⟨Z736,(R Z4773 u78 78),Z736,Z736⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5413 u120 120),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6454,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3713,(R (R Z7684 u46 46) u64 64),Z3713,Z3713⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R (R Z5725 u109 109) u112 112),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u57 Z2929 57),(R Z6852 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4012 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R (R Z4901 u78 78) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1998 u47 47),(R Z5753 u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2949 57),Z6972,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z254 u22 22) u38 38),Z4305,(R (R Z254 u22 22) u38 38),(R (R Z254 u22 22) u38 38)⟩,⟨Z1300,(R (R Z5047 u15 15) u120 120),Z1300,Z1300⟩,⟨Z2198,(R (R Z5833 u109 109) u120 120),Z2198,Z2198⟩,⟨(R Z3237 u47 47),(R Z7301 u16 16),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z541,(R (R Z4664 u112 112) u124 124),Z541,Z541⟩,⟨Z1498,Z5338,Z1498,Z1498⟩,⟨Z2560,Z6126,Z2560,Z2560⟩,⟨Z3540,(R (R Z7479 u16 16) u46 46),Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4796 u78 78) u124 124),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u102 Z1744 102),Z5550,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u117 Z2745 117),Z6545,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3761,Z7736,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4056 u15 15),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R u86 Z1128 86) u118 118),(R Z4947 u15 15),(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨Z2030,(R (R Z5771 u112 112) u124 124),Z2030,Z2030⟩,⟨(R u57 Z3001 57),(R Z7070 u16 16),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4416,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1330,Z5207,Z1330,Z1330⟩,⟨Z2239,(R (R Z5849 u112 112) u120 120),Z2239,Z2239⟩,⟨Z3317,(R Z7379 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4710 u120 120) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u86 Z1544 86),Z5381,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2635,(R Z6302 u16 16),Z2635,Z2635⟩,⟨Z3595,(R Z7577 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R u86 Z901 86),(R (R Z4851 u78 78) u109 109),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1816,(R (R Z5569 u112 112) u124 124),Z1816,Z1816⟩,⟨(R u53 Z2819 53),(R Z6686 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3803,(R Z7790 u64 64),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4106 u15 15) u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1163,(R (R Z5008 u15 15) u120 120),Z1163,Z1163⟩,⟨(R u121 Z2123 121),(R (R Z5789 u109 109) u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3073 u64 64),Z7132,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z387,Z4554,Z387,Z387⟩,⟨(R u27 Z1364 27),Z5275,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z5866 u124 124),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3373,(R Z7423 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4741 u15 15) u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1599,(R (R Z5399 u112 112) u120 120),Z1599,Z1599⟩,⟨Z2670,(R Z6386 u46 46),Z2670,Z2670⟩,⟨Z3645,Z7647,Z3645,Z3645⟩⟩,⟨⟨(R u4 Z976 4),(R Z4867 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),Z5586,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2883 u64 64),(R Z6787 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4246,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1209 86),(R Z5027 u15 15),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2175,(R Z5812 u120 120),Z2175,Z2175⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7223 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z456,(R Z4611 u124 124),Z456,Z456⟩,⟨Z1447,(R Z5300 u124 124),Z1447,Z1447⟩,⟨(R (R u111 (R Z2449 u109 109) 111) u112 112),Z6034,(R (R u111 (R Z2449 u109 109) 111) u112 112),(R (R u111 (R Z2449 u109 109) 111) u112 112)⟩,⟨Z3424,(R (R Z7449 u16 16) u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u111 Z740 111),(R (R Z4777 u78 78) u112 112),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1659,Z5417,Z1659,Z1659⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6490 u64 64),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3721,(R Z7696 u64 64),Z3721,Z3721⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4884 u78 78) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z1952 102),(R Z5732 u112 112),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u121 Z2933 121),(R Z6873 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32263 ok32263)
