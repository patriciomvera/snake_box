import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s26662 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3359067) (lf 11811815472) (lf 155655)) (node (lf 1035920284480454790) (lf 1008919572671741980) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107537483) (lf 131955086458956) (lf 6107537483) (lf 6107537483)) (node (lf 7315693613) (lf 6789068428839538032652) (lf 7315693613) (lf 7315693613))) (node (node (lf 9597722763) (lf 98965106622492) (lf 9597722763) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 113255335444510) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972254741) (lf 9371954907919625748556) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 7010456380421731205134) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 13691297868) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 1144027563506122796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510272543) (lf 8855464099248444571744) (lf 6510272543) (lf 6510272543)) (node (lf 2089211) (lf 101165002326036) (lf 2089211) (lf 2089211))) (node (node (lf 33537051025429) (lf 139646903238746) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638307647519) (lf 8855464075059188760628) (lf 34638307647519) (lf 34638307647519)) (node (lf 9076843046387410583718) (lf 15235022880) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195173) (lf 104463939911706) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3506533) (lf 127555697705016) (lf 1335443)) (node (lf 12416524455) (lf 1135032458745249820) (lf 12416524455) (lf 12416524455)) (node (lf 121509793849541) (lf 15301640276) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449927759) (lf 6125039685380314759180) (lf 7449927759) (lf 7449927759))) (node (node (lf 918813498284261508) (lf 102263507337260) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131953275027600) (lf 1080981565829988382) (lf 131953275027600) (lf 131953275027600)) (node (lf 119311441748119) (lf 963883575995449422) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 7305739393590442262542) (lf 7852564533) (lf 7852564533))) (node (node (lf 84022336846697872777953286) (lf 16107044869) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136351858458776) (lf 927837185984872494) (lf 136351858458776) (lf 136351858458776)) (node (lf 1843297) (lf 1022401787203895308) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 7010456384819777716246) (lf 2089087) (lf 2089087))) (node (node (lf 34636831121423) (lf 1144050653250650119) (lf 34636831121423) (lf 34636831121423)) (node (lf 14161600707) (lf 15301640246) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404901) (lf 15235153968) (lf 132506789404901) (lf 132506789404901)) (node (lf 3506485) (lf 990895282852429856) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1171591) (lf 3391859) (lf 891820483728162884) (lf 1171591)) (node (lf 12550758563) (lf 12080021534) (lf 12550758563) (lf 12550758563)) (node (lf 7449747535) (lf 15435874394) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913489) (lf 7231952416195958210572) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187857) (lf 1080959577006932014) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 1117019159478976542) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769429) (lf 9298185947122674466894) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798647) (lf 14765113358) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825475609) (lf 1117004866700378188) (lf 3825475609) (lf 3825475609)) (node (lf 103916399583387) (lf 8265069182209072152622) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892579) (lf 1022405086275698708) (lf 1892579) (lf 1892579)) (node (lf 3227913) (lf 828744800177422358) (lf 3227913) (lf 3227913))) (node (node (lf 87046200935750735069642768) (lf 112155286667292) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1630279) (lf 1144039658134208566) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 16845865020) (lf 909421) (lf 909421)) (node (lf 3195205) (lf 96768029491236) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1187973) (lf 3416479) (lf 1044956074325377112) (lf 1187973)) (node (lf 26941189349391) (lf 13690830878) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843418185) (lf 138553901154406) (lf 62127843418185) (lf 62127843418185)) (node (lf 974947) (lf 5903624714399380570126) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 1089590) (lf 11879587985) (lf 11879587985)) (node (lf 134702591025317) (lf 13690830892) (lf 134702591025317) (lf 134702591025317)) (node (lf 9150593986187843141784) (lf 1008923970718351446) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905641238745) (lf 720657309608706068) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 50029725442067) (lf 139646903238740) (lf 50029725442067) (lf 50029725442067)) (node (lf 68723570810909) (lf 139650057355316) (lf 68723570810909) (lf 68723570810909)) (node (lf 8707908163813707907236) (lf 1022407285701640218) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211543) (lf 720660608143589402) (lf 3211543) (lf 3211543))) (node (node (lf 55528894341157) (lf 688156) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416071) (lf 8855364999165921312826) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 15235481688) (lf 1958115) (lf 1958115)) (node (lf 3244369) (lf 8560172046994641551398) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 127555160834096) (lf 548875)) (node (lf 2751782949) (lf 117653784674332) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 13825114190) (lf 13758980235) (lf 13758980235)) (node (lf 16175177957) (lf 81373255860236) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403045515) (lf 112159112134684) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 1035941170838618142) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308434414017740820) (lf 8855473095452583051340) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859763) (lf 6936696425724523053070) (lf 1859763) (lf 1859763))) (node (node (lf 46732801187861) (lf 1089620) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136309) (lf 1026938369496236076) (lf 66524279136309) (lf 66524279136309)) (node (lf 6107619407) (lf 9150621013826612281444) (lf 6107619407) (lf 6107619407)) (node (lf 14020088513050675347516) (lf 104463537258516) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537319477261) (lf 1035953267681312868) (lf 33537319477261) (lf 33537319477261)) (node (lf 140200551866543) (lf 9150620987438333214772) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500755045) (lf 1022420480512458788) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309863) (lf 10335420442) (lf 3309863) (lf 3309863)))) (node (node (node (lf 106501) (lf 3457383) (lf 891816085681651772) (lf 106501)) (node (lf 15637749925) (lf 1117024657037197340) (lf 15637749925) (lf 15637749925)) (node (lf 121509793800333) (lf 16912449620) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 720652911562194956) (lf 7449731119) (lf 7449731119))) (node (node (lf 81604190059559036492267526) (lf 125353251864620) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3691421747) (lf 123151745499166) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 8855401038958056620110) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114357) (lf 846754800640425998) (lf 16712114357) (lf 16712114357))) (node (node (lf 83573018345606) (lf 16643981319) (lf 83573018345606) (lf 83573018345606)) (node (lf 1531963) (lf 113261375242286) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 1022420478901846028) (lf 53332287299617) (lf 53332287299617)) (node (lf 1148555360443678910) (lf 6789122477532624715798) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 34636696870935) (lf 245788) (lf 34636696870935) (lf 34636696870935)) (node (lf 46734412161093) (lf 16912449590) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789404841) (lf 1022420481854636088) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473719) (lf 882793493264105504) (lf 3473719) (lf 3473719)))) (node (node (node (lf 139271) (lf 3539315) (lf 13153992772) (lf 139271)) (node (lf 24741897609229) (lf 442398) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813078204559) (lf 17046683738) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510992432) (lf 990895281510252556) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435957263) (lf 12080685108) (lf 5435957263) (lf 5435957263)) (node (lf 33538661720085) (lf 918829986595848236) (lf 33538661720085) (lf 33538661720085)) (node (lf 103972048137830297449857048) (lf 117653784674388) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712130775) (lf 7010438369321756573716) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805780631) (lf 963883579015348302) (lf 10805780631) (lf 10805780631)) (node (lf 9224227824150620029082) (lf 12080037940) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731139018789) (lf 1022420479438716948) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195149) (lf 846759198686937110) (lf 3195149) (lf 3195149))) (node (node (lf 15033704600) (lf 11677319196) (lf 15033704600) (lf 15033704600)) (node (lf 98531217821732469624815622) (lf 113262180548666) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909411) (lf 1044942873944719428) (lf 909411) (lf 909411)) (node (lf 3162439) (lf 11006509092) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253521) (lf 3539325) (lf 1253521) (lf 1253521)) (node (lf 25841409253391) (lf 737310) (lf 25841409253391) (lf 25841409253391)) (node (lf 101553310987325458780586000) (lf 139654083887216) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 5682272792713718054926) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 131950321729590) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 737324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 138553499295948) (lf 9371954913417183887446) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121531563521933528) (lf 7231862348601457147924) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 85231410240267290920763402) (lf 1026938371845161046) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 138551150198964) (lf 9371864822732938641460) (lf 138551150198964) (lf 138551150198964)) (node (lf 57731273252903) (lf 124809334964250) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326231) (lf 6789194537325686030362) (lf 3326231) (lf 3326231))) (node (node (lf 125906229469349) (lf 15301640220) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028805) (lf 9371909862027747311674) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 2056412) (lf 1859787) (lf 1859787)) (node (lf 3391829) (lf 8560118009296671146032) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 103366441533496) (lf 1204357)) (node (lf 3288670245) (lf 125351037190172) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 125358150811726) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 82472767504396) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624369291) (lf 136348368306204) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688745) (lf 1144027563506122782) (lf 62125695688745) (lf 62125695688745)) (node (lf 5973401671) (lf 9372062994310682837068) (lf 5973401671) (lf 5973401671)) (node (lf 8389599349) (lf 90169483231246) (lf 8389599349) (lf 8389599349))) (node (node (lf 83418980840616371656237060) (lf 1089626) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11511025036863824265240) (lf 139646433181740) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6107553823) (lf 9372081021903331885156) (lf 6107553823) (lf 6107553823)) (node (lf 1711436585663037500) (lf 9932767252) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10478020867438799912972) (lf 1144039658604183652) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 139650796044462) (lf 12482723894) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500754985) (lf 1022420480646676518) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522861) (lf 90170691190816) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1155205) (lf 3539307) (lf 14765490236) (lf 1155205)) (node (lf 8560118009301034123428) (lf 102258474057758) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 990904631520952460) (lf 125358687682646) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194287) (lf 6494001588452941152268) (lf 16175194287) (lf 16175194287))) (node (node (lf 113809185431691) (lf 810743599364210734) (lf 113809185431691) (lf 113809185431691)) (node (lf 92484965266054652776169490) (lf 136347495645214) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1108004270019068054) (lf 1026933971449757774) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8523817079) (lf 882783597659455502) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 17046683653) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 123156980039726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101296800) (lf 1130488178395004942) (lf 15101296800) (lf 15101296800)) (node (lf 3227907) (lf 87970996813846) (lf 3227907) (lf 3227907))) (node (node (lf 4228112411) (lf 117653515780124) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 963883575726948406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803273) (lf 16845832248) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359035) (lf 10738073632) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598041) (lf 3424633) (lf 120959567265862) (lf 598041)) (node (lf 33538124849165) (lf 139646432886814) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071970524325265550) (lf 139653010145376) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507124990184) (lf 882782498147827724) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3288604689) (lf 1026919680013271092) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447603) (lf 442412) (lf 103916265447603) (lf 103916265447603)) (node (lf 136903762043081) (lf 1035953265466703956) (lf 136903762043081) (lf 136903762043081)) (node (lf 2039929) (lf 6789095454835348815892) (lf 2039929) (lf 2039929))) (node (node (lf 12416393365) (lf 1144027563976278094) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504365) (lf 12080283700) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307766132933) (lf 1022420479572934678) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244303) (lf 990900779739562006) (lf 3244303) (lf 3244303))) (node (node (lf 2617548835) (lf 1144013269854748700) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 125356808634426) (lf 127008023109831) (lf 127008023109831)) (node (lf 811051) (lf 15235334214) (lf 811051) (lf 811051)) (node (lf 3342663) (lf 8560081975002093977638) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646745) (lf 3441023) (lf 1646745) (lf 1646745)) (node (lf 105015240155307) (lf 16107044894) (lf 105015240155307) (lf 105015240155307)) (node (lf 6107603027) (lf 8412643151291691417676) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 6936651389728249266190) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 12482723845) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 16107044908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16913244364) (lf 1135030259721961562) (lf 16913244364) (lf 16913244364)) (node (lf 1121531562716496056) (lf 6789149498030877360148) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12483518610) (lf 1117010363385823239) (lf 12483518610) (lf 12483518610)) (node (lf 16912982196) (lf 1080962874132299828) (lf 16912982196) (lf 16912982196)) (node (lf 131407277777095) (lf 1022408385615937568) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440925) (lf 7010591495007622332442) (lf 3440925) (lf 3440925))) (node (node (lf 1026919682161262724) (lf 16912449564) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490512069) (lf 9372026955618059157562) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 6124958620587021942796) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3408215) (lf 882802289357127728) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 8560181064089500958776) (lf 1204359)) (node (lf 7046832169) (lf 1144037459110920220) (lf 7046832169) (lf 7046832169)) (node (lf 12249124497688531386436) (lf 139651802185806) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523751535) (lf 6936669403027247153164) (lf 8523751535) (lf 8523751535))) (node (node (lf 81000833945388945089052676) (lf 245767) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030849681) (lf 139646433132574) (lf 132503030849681) (lf 132503030849681)) (node (lf 5839052823) (lf 1035941170838667342) (lf 5839052823) (lf 5839052823)) (node (lf 8389566565) (lf 990888684574605326) (lf 8389566565) (lf 8389566565))) (node (node (lf 98966046916740) (lf 15301640197) (lf 98966046916740) (lf 98966046916740)) (node (lf 136901614280873) (lf 1144050653250650156) (lf 136901614280873) (lf 136901614280873)) (node (lf 8523538463) (lf 9372081028500401651824) (lf 8523538463) (lf 8523538463)) (node (lf 1139548161054703804) (lf 14765162516) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2214846491) (lf 1144040758250029158) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 688182) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738633) (lf 15235072038) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195187) (lf 7305703374689027883040) (lf 3195187) (lf 3195187)))) (node (node (node (lf 122887) (lf 3441009) (lf 12751339582) (lf 122887)) (node (lf 3020251147) (lf 6040158238) (lf 3020251147) (lf 3020251147)) (node (lf 1062970472097415308) (lf 138552827412566) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114718415) (lf 7231916387398939181068) (lf 17114718415) (lf 17114718415))) (node (node (lf 927820697673220230) (lf 95666437783598) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550824099) (lf 1035953265466703902) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 8412724217184495861838) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 108861181181966) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893719) (lf 112159112200268) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559979) (lf 138550143057966) (lf 105016045559979) (lf 105016045559979)) (node (lf 827491) (lf 120955809325070) (lf 827491) (lf 827491)) (node (lf 3514795) (lf 6936768487716607623190) (lf 3514795) (lf 3514795))) (node (node (lf 4228112399) (lf 136347495153692) (lf 4228112399) (lf 4228112399)) (node (lf 918844288368394372) (lf 117653784674358) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8855486620552901755048) (lf 124809335242812) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3506491) (lf 6789149506826970382372) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1187975) (lf 3187075) (lf 127556637229126) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 963872580610506782) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843434573) (lf 138553766936676) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507124957360) (lf 9395896332) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10805715087) (lf 1116991671687872519) (lf 10805715087) (lf 10805715087)) (node (lf 103915996995733) (lf 12482723884) (lf 103915996995733) (lf 103915996995733)) (node (lf 1117015867454570696) (lf 1117024657037197396) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872496543863466033208) (lf 84672327663636) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14564139161) (lf 126452763508820) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860077) (lf 125356405981236) (lf 68723570860077) (lf 68723570860077)) (node (lf 128108474179749) (lf 15234940950) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227925) (lf 6493974574551758274586) (lf 3227925) (lf 3227925))) (node (node (lf 11476967587) (lf 1080966172666970140) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489772093574) (lf 138550948364346) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941731) (lf 1007696) (lf 1941731) (lf 1941731)) (node (lf 3490125) (lf 101166210285606) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1812045835) (lf 9059942428) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155279) (lf 927853678659469342) (lf 105015240155279) (lf 105015240155279)) (node (lf 117661905731730) (lf 963882476483821644) (lf 117661905731730) (lf 117661905731730)) (node (lf 2056439) (lf 990874390923231246) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 1026922978548154426) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930775) (lf 927853678659469356) (lf 34638441930775) (lf 34638441930775)) (node (lf 8523620443) (lf 1144039658134208602) (lf 8523620443) (lf 8523620443)) (node (lf 1040507) (lf 7010555462912068419604) (lf 1040507) (lf 1040507))) (node (node (lf 18143888236565) (lf 125353251864666) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705591) (lf 1080962874132348980) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407143297191) (lf 1022425977802244128) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211553) (lf 7231979445490303877146) (lf 3211553) (lf 3211553))) (node (node (lf 88858040197222780681601030) (lf 1026932871938015260) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012101) (lf 13690945612) (lf 15638012101) (lf 15638012101)) (node (lf 7584194637) (lf 5682263784414951669772) (lf 7584194637) (lf 7584194637)) (node (lf 3227993) (lf 8560181059691454447664) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 548871) (lf 3391835) (lf 118759067680816) (lf 548871)) (node (lf 1035923583082487942) (lf 1080977167783411740) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107553867) (lf 136353133035596) (lf 6107553867) (lf 6107553867)) (node (lf 8389501005) (lf 6936642381429482881036) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403029131) (lf 102263507337244) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 963883575726948382) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327403610133) (lf 8486529206778466173004) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056403) (lf 84671925010446) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 13825515598) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 131948912214060) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523620431) (lf 9371972933313251541088) (lf 8523620431) (lf 8523620431)) (node (lf 2056379) (lf 846758099175309332) (lf 2056379) (lf 2056379))) (node (node (lf 33537051025421) (lf 1026943867054456839) (lf 33537051025421) (lf 33537051025421)) (node (lf 69823216672815) (lf 9150611980239078457396) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870067985174806694) (lf 16845635616) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227941) (lf 882790194729222170) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3359079) (lf 104466221613116) (lf 1597587)) (node (lf 15637749927) (lf 1080990361923141660) (lf 15637749927) (lf 15637749927)) (node (lf 112713566560397) (lf 15435874388) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 6493974566855176880140) (lf 7449927727) (lf 7449927727))) (node (node (lf 112159649513604) (lf 360453) (lf 112159649513604) (lf 112159649513604)) (node (lf 1080961229026295952) (lf 1117010363385823262) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804250415303) (lf 8265105228598277226574) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 828740402130911246) (lf 7852433461) (lf 7852433461))) (node (node (lf 84023517438318590189256710) (lf 16107217008) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1116994424494424216) (lf 102266258800686) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510288977) (lf 1022405085738827788) (lf 6510288977) (lf 6510288977)) (node (lf 14093884496544902529086) (lf 8559982887014198624278) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214846479) (lf 1144052852877934716) (lf 2214846479) (lf 2214846479)) (node (lf 14161633475) (lf 15435874358) (lf 14161633475) (lf 14161633475)) (node (lf 136904835916005) (lf 11812167728) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522869) (lf 103364830920736) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1237127) (lf 3424627) (lf 990900782826569796) (lf 1237127)) (node (lf 12550758539) (lf 98962086723614) (lf 12550758539) (lf 12550758539)) (node (lf 5436465167) (lf 16107044954) (lf 5436465167) (lf 5436465167)) (node (lf 62129856716849) (lf 7305739392490930634764) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1140973581) (lf 1116988374025961518) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286629) (lf 1144046255204073502) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426865689) (lf 9371972923417646891086) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986667575) (lf 127552879132686) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972959257) (lf 1135019265209892940) (lf 5972959257) (lf 5972959257)) (node (lf 105015911276699) (lf 8486430111093989425198) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859779) (lf 1022407285298987028) (lf 1859779) (lf 1859779)) (node (lf 3260681) (lf 7969822184643240591382) (lf 3260681) (lf 3260681))) (node (node (lf 10625756950164884619280) (lf 113254932512796) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 56630687948871) (lf 1144046255204073526) (lf 56630687948871) (lf 56630687948871)) (node (lf 893027) (lf 1044959920871243838) (lf 893027) (lf 893027)) (node (lf 3227973) (lf 7010591500505180471332) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1253509) (lf 3441021) (lf 14765719640) (lf 1253509)) (node (lf 34637904994343) (lf 13825064990) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192781) (lf 139653412798566) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 6493920524759159963662) (lf 974899) (lf 974899))) (node (node (lf 792721505079378060) (lf 113258757996598) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 134702591025301) (lf 13825065004) (lf 134702591025301) (lf 134702591025301)) (node (lf 1117015867454455960) (lf 1080981565830021206) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905641238713) (lf 990879888884105236) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 50029725442059) (lf 117656670388310) (lf 50029725442059) (lf 50029725442059)) (node (lf 68723570745373) (lf 7600977391653600460852) (lf 68723570745373) (lf 68723570745373)) (node (lf 9003056068993060733092) (lf 1022413882771505178) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227927) (lf 8560009910810986151962) (lf 3227927) (lf 3227927))) (node (node (lf 88253503491431971867082756) (lf 14362001436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286983) (lf 9371873833230728282170) (lf 5973286983) (lf 5973286983)) (node (lf 2056431) (lf 16846094424) (lf 2056431) (lf 2056431)) (node (lf 3260753) (lf 108862791794726) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286739) (lf 3539291) (lf 7010609525898806263864) (lf 286739)) (node (lf 3288670247) (lf 1035945568885194780) (lf 3288670247) (lf 3288670247)) (node (lf 13893198019) (lf 117661569302606) (lf 13893198019) (lf 13893198019)) (node (lf 16980517101) (lf 5903633720499123699724) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476787339) (lf 117656670355484) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 1080977167783411742) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308436063486509076) (lf 9150621000632472748108) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1728691) (lf 7010483402019495477262) (lf 1728691) (lf 1728691))) (node (node (lf 83417800140907063963435012) (lf 1106004) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136297) (lf 1144031961552699436) (lf 66524279136297) (lf 66524279136297)) (node (lf 8523571287) (lf 9371981942711529554020) (lf 8523571287) (lf 8523571287)) (node (lf 1711436586065756220) (lf 7969876226739257507860) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 33537050976269) (lf 1117018060839911524) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819316910) (lf 9150666023434607001652) (lf 12819316910) (lf 12819316910)) (node (lf 66528037642343) (lf 1044959919126413348) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375405) (lf 118757591285786) (lf 3375405) (lf 3375405)))) (node (node (node (lf 172037) (lf 3359083) (lf 108864268189756) (lf 172037)) (node (lf 12416589993) (lf 1144046255204073500) (lf 12416589993) (lf 12416589993)) (node (lf 130305886822541) (lf 17046683732) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194343) (lf 990879888347234316) (lf 16175194343) (lf 16175194343))) (node (node (lf 81605370651179753903570950) (lf 136348368306220) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3959857203) (lf 125351037190174) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 9298122896727891165262) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549861) (lf 103363622961166) (lf 16980549861) (lf 16980549861))) (node (node (lf 963853893275631750) (lf 16912449541) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 32439015923739) (lf 11677630510) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401054597152) (lf 120955675107340) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 140204511772862) (lf 6936696430122569564182) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 2080595991) (lf 112155286552604) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 17046683702) (lf 55531042054213) (lf 55531042054213)) (node (lf 136905372803301) (lf 120958627897400) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227961) (lf 107762877497376) (lf 3227961) (lf 3227961)))) (node (node (node (lf 204807) (lf 3252619) (lf 8560262135479863541828) (lf 204807)) (node (lf 33538393350181) (lf 113254932594718) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405532684431) (lf 131956428636256) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510795824) (lf 103363488743436) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214731789) (lf 918833288956182580) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337380) (lf 12080021548) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509769) (lf 1080981565829988436) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783975) (lf 82473304375316) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393367) (lf 1026933973798649934) (lf 12416393367) (lf 12416393367)) (node (lf 9224218816401005428890) (lf 102266661453876) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280644) (lf 15234924564) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244301) (lf 103364159832086) (lf 3244301) (lf 3244301))) (node (node (lf 15033704592) (lf 12080021532) (lf 15033704592) (lf 15033704592)) (node (lf 98531217821735768226848774) (lf 12482936890) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909387) (lf 15235317828) (lf 909387) (lf 909387)) (node (lf 3211591) (lf 14765293604) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384593) (lf 3359103) (lf 1384593) (lf 1384593)) (node (lf 34637770711055) (lf 15033171998) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901350691461298454544) (lf 138555109113976) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 679987) (lf 5903633721598635327502) (lf 679987) (lf 679987))) (node (node (lf 3422724115) (lf 136348368306230) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424759956) (lf 15033172012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15034196172) (lf 9371972927815693402198) (lf 15034196172) (lf 15034196172)) (node (lf 1121531563521933496) (lf 990882087907393556) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85232590831888008332066826) (lf 1035945571099918422) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 138551150198964) (lf 8486430114392524308532) (lf 138551150198964) (lf 138551150198964)) (node (lf 108203214782563847118798918) (lf 15234973722) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162395) (lf 792718202181648410) (lf 3162395) (lf 3162395))) (node (node (lf 810740302977712260) (lf 15435874332) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5973352521) (lf 1116994970223067194) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 15571116136) (lf 1859755) (lf 1859755)) (node (lf 3424597) (lf 101166881374256) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 104465953177656) (lf 1335429)) (node (lf 3825541157) (lf 131948912263196) (lf 3825541157) (lf 3825541157)) (node (lf 44535388921869) (lf 131955220676686) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980484301) (lf 5903651734897633214476) (lf 16980484301) (lf 16980484301))) (node (node (lf 7453250302387237781643) (lf 139646903238684) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688721) (lf 117653516222494) (lf 62125695688721) (lf 62125695688721)) (node (lf 5973401623) (lf 9372081008709192351820) (lf 5973401623) (lf 5973401623)) (node (lf 8121131109) (lf 747675608838094862) (lf 8121131109) (lf 8121131109))) (node (node (lf 810731505810817156) (lf 1106010) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94300641405253634983526424) (lf 1144037459110920236) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8523571231) (lf 9372026979807314968678) (lf 8523571231) (lf 8523571231)) (node (lf 139104664395965) (lf 8560262109091584475156) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 18144022454295) (lf 1144039658738401380) (lf 18144022454295) (lf 18144022454295)) (node (lf 17047216302) (lf 1144016568389681206) (lf 17047216302) (lf 17047216302)) (node (lf 66528037642341) (lf 1022421580158320678) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359023) (lf 6494001599448057430048) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1220741) (lf 3285391) (lf 127555966140476) (lf 1220741)) (node (lf 3154485291) (lf 360478) (lf 3154485291) (lf 3154485291)) (node (lf 1062962225558880396) (lf 126458199326806) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718439) (lf 91268860657676) (lf 17114718439) (lf 17114718439))) (node (node (lf 113811198713999) (lf 837765197128482862) (lf 113811198713999) (lf 113811198713999)) (node (lf 12550840499) (lf 139646433181726) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 1080977167783510094) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147495) (lf 8560172033800502018062) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910037) (lf 17046741118) (lf 1677910037) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 125356003328046) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101264032) (lf 1022420479036063758) (lf 15101264032) (lf 15101264032)) (node (lf 3326211) (lf 7305658333195195957270) (lf 3326211) (lf 3326211))) (node (node (lf 34636696838159) (lf 6040043548) (lf 34636696838159) (lf 34636696838159)) (node (lf 97926681115941660810297348) (lf 1144027563506122806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803241) (lf 1022424880169648188) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391803) (lf 118757993938976) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598057) (lf 3449251) (lf 1044943972181082182) (lf 598057)) (node (lf 90671650296583557193433100) (lf 12482723870) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130855776895118) (lf 126459138850916) (lf 130855776895118) (lf 130855776895118)) (node (lf 1085498367919587504) (lf 8560172032700990390284) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5436088337) (lf 1026919677798285319) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740197) (lf 5637586988) (lf 101716973740197) (lf 101716973740197)) (node (lf 136903762043033) (lf 1117018059967332436) (lf 136903762043033) (lf 136903762043033)) (node (lf 66527500640313) (lf 6936669407425293664276) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563877013) (lf 1144027564110495822) (lf 14563877013) (lf 14563877013)) (node (lf 33539064504349) (lf 117659824472116) (lf 33539064504349) (lf 33539064504349)) (node (lf 130307766132901) (lf 1130507970141470742) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260687) (lf 10066984982) (lf 3260687) (lf 3260687))) (node (node (lf 2885984291) (lf 442396) (lf 2885984291) (lf 2885984291)) (node (lf 7896134315035445444742) (lf 126456320278586) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 614443) (lf 16845946950) (lf 614443) (lf 614443)) (node (lf 3375437) (lf 96768163708966) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646761) (lf 3539327) (lf 1646761) (lf 1646761)) (node (lf 97318524510351) (lf 16643981342) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107619411) (lf 9298086866831360507980) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 7010438366023221690382) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 12483338298) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930803) (lf 16643981356) (lf 34638441930803) (lf 34638441930803)) (node (lf 138553499295948) (lf 1144037459110920282) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121530463204868280) (lf 91269397528596) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12483518602) (lf 1117010364392734806) (lf 12483518602) (lf 12483518602)) (node (lf 1564735) (lf 1144013269855010868) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 1022413883174158368) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490077) (lf 101165404979226) (lf 3490077) (lf 3490077))) (node (node (lf 1026919682362613892) (lf 17046683676) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14564270279) (lf 9372080998813587701818) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 6493893502061884063756) (lf 1941613) (lf 1941613)) (node (lf 3424599) (lf 990899681972748336) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204363) (lf 3391845) (lf 1044936275599687736) (lf 1204363)) (node (lf 7046897705) (lf 1035953265466703900) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531386380) (lf 14362001492) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584211023) (lf 7010456379322219577356) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017453136398098436) (lf 113258757996574) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318457376912) (lf 117653784674334) (lf 97318457376912) (lf 97318457376912)) (node (lf 7986667543) (lf 1080977167783460942) (lf 7986667543) (lf 7986667543)) (node (lf 8389566549) (lf 96766553096206) (lf 8389566549) (lf 8389566549))) (node (node (lf 98966248267908) (lf 15301910628) (lf 98966248267908) (lf 98966248267908)) (node (lf 136901614280857) (lf 1144052852273938476) (lf 136901614280857) (lf 136901614280857)) (node (lf 8523472927) (lf 2056291) (lf 8523472927) (lf 8523472927)) (node (lf 1139548161054572732) (lf 127553281785876) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 18144022421519) (lf 1135039056419192944) (lf 18144022421519) (lf 18144022421519)) (node (lf 13624713411) (lf 14362001462) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738601) (lf 16845684774) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375413) (lf 792721500716531744) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3457393) (lf 118760007204926) (lf 188423)) (node (lf 3959808043) (lf 131948911886366) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 139652339056726) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 792710505600253964) (lf 17114718383) (lf 17114718383))) (node (node (lf 7600842263877932630150) (lf 963865986695086126) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824083) (lf 1080989262411497502) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 9298167932724164952142) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800663) (lf 120955809169422) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797333) (lf 963882479369502796) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559963) (lf 139649654702126) (lf 105016045559963) (lf 105016045559963)) (node (lf 843875) (lf 15234875406) (lf 843875) (lf 843875)) (node (lf 3383707) (lf 990888685111476246) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 139646432690204) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 1080981565829988406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150634525732254580904) (lf 12617277500) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522875) (lf 7010510435711887654948) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1253511) (lf 3219847) (lf 14496235600) (lf 1253511)) (node (lf 90673421238059478307602444) (lf 102260621656094) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62127843434569) (lf 139653278580836) (lf 62127843434569) (lf 62127843434569)) (node (lf 132506990739632) (lf 118756651761676) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 11879456911) (lf 1144013269854748677) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447589) (lf 102260219002924) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008925627905540248) (lf 1144046255204073556) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905775456473) (lf 6493974571253223391252) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1269787) (lf 131950321729620) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 131953475846196) (lf 68723570860061) (lf 68723570860061)) (node (lf 134705543946405) (lf 16845553686) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277077) (lf 6789122479731647971354) (lf 3277077) (lf 3277077))) (node (node (lf 12013838499) (lf 1144016568389681180) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 139650460008506) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056429) (lf 2056272) (lf 2056429) (lf 2056429)) (node (lf 3457359) (lf 103365233573926) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2885787659) (lf 95666437472284) (lf 2885787659) (lf 2885787659)) (node (lf 131403519221903) (lf 112156226453534) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972369477) (lf 1035940071327088716) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023651) (lf 82472901722126) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 1080966174076698682) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 1026932871938015276) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510305311) (lf 1144046255204073562) (lf 6510305311) (lf 6510305311)) (node (lf 1007707) (lf 792714903646765076) (lf 1007707) (lf 1007707))) (node (node (lf 18143888236557) (lf 131950321729626) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576082975) (lf 1144013269855060020) (lf 34638576082975) (lf 34638576082975)) (node (lf 135805189808295) (lf 124809335013408) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244321) (lf 7305766421785276301338) (lf 3244321) (lf 3244321))) (node (node (lf 88859811084653856798556166) (lf 1080976068271767580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143177) (lf 123158993305676) (lf 15638143177) (lf 15638143177)) (node (lf 7584194605) (lf 5903624713299868942348) (lf 7584194605) (lf 7584194605)) (node (lf 3277145) (lf 108863462883376) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155659) (lf 3440987) (lf 1044956071641022512) (lf 155659)) (node (lf 1035923583015338118) (lf 1144027563506122780) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893214411) (lf 138552156323916) (lf 13893214411) (lf 13893214411)) (node (lf 8389500973) (lf 666609716033650700) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476770955) (lf 229381) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 1008919572671741982) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308436063486623812) (lf 8855464088253328293964) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056371) (lf 6493974567954688507918) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 13825531982) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 139646433132588) (lf 1515577) (lf 1515577)) (node (lf 6510207007) (lf 8855473106447699329120) (lf 6510207007) (lf 6510207007)) (node (lf 2072701) (lf 990895282047123476) (lf 2072701) (lf 2072701))) (node (node (lf 18143888187405) (lf 1117015860944044039) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216672799) (lf 9371972909123995729972) (lf 69823216672799) (lf 69823216672799)) (node (lf 1908841) (lf 1022408385884373028) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 7969876230037792391194) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3408231) (lf 882808886426894396) (lf 1597603)) (node (lf 11879653541) (lf 1117019159478976540) (lf 11879653541) (lf 11879653541)) (node (lf 121509793849485) (lf 16107044948) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735119) (lf 6789122472035066576908) (lf 8523735119) (lf 8523735119))) (node (node (lf 112159850864772) (lf 1089580) (lf 112159850864772) (lf 112159850864772)) (node (lf 131953274978448) (lf 1135024762163740702) (lf 131953274978448) (lf 131953274978448)) (node (lf 119311441649815) (lf 8412679181188222074958) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980582645) (lf 8560117990604973473806) (lf 16980582645) (lf 16980582645))) (node (node (lf 84023517546404981246148614) (lf 16643981317) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136351858360472) (lf 7600896323561772761134) (lf 136351858360472) (lf 136351858360472)) (node (lf 6510288929) (lf 1022408384273760268) (lf 6510288929) (lf 6510288929)) (node (lf 140204310388927) (lf 84672461881366) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4228128799) (lf 2953035804) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 16107044918) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 16845766704) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408183) (lf 104464342564896) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1368199) (lf 3473779) (lf 8560181070686570725444) (lf 1368199)) (node (lf 26941055131685) (lf 1080962874132037662) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302181903) (lf 16643981402) (lf 5302181903) (lf 5302181903)) (node (lf 62129454063665) (lf 828739302619283468) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731791) (lf 1144009971790233646) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286613) (lf 1144050653250650142) (lf 33538930286613) (lf 33538930286613)) (node (lf 103971162662587912732344344) (lf 8855473096552094679118) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114800375) (lf 5903633724897170210836) (lf 17114800375) (lf 17114800375))) (node (node (lf 5973155865) (lf 1144026464464650316) (lf 5973155865) (lf 5973155865)) (node (lf 105015911211163) (lf 9150512897748741242926) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859747) (lf 828743701940862996) (lf 1859747) (lf 1859747)) (node (lf 3293449) (lf 8560117995003019984918) (lf 3293449) (lf 3293449))) (node (node (lf 10625756950164750401552) (lf 6040158236) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 98530627489893313900199942) (lf 1144052852273938486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 15235268670) (lf 893003) (lf 893003)) (node (lf 3260741) (lf 101166076067876) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384581) (lf 3473789) (lf 127557845188696) (lf 1384581)) (node (lf 26941189316623) (lf 688158) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418129) (lf 136355548954736) (lf 62127843418129) (lf 62127843418129)) (node (lf 1007667) (lf 6936642382528994508814) (lf 1007667) (lf 1007667))) (node (node (lf 1204243) (lf 9060433974) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 688172) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765696388194831515674) (lf 1135024762163773526) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 136905641107641) (lf 87970862596116) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 50031738724379) (lf 1008923973335646294) (lf 50031738724379) (lf 50031738724379)) (node (lf 139100906021045) (lf 8486421107193269551156) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074083391570215076) (lf 1022420479841370138) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277079) (lf 87971265249306) (lf 3277079) (lf 3277079))) (node (node (lf 88255274414891845003001860) (lf 737308) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028807) (lf 1080966172667183162) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 1802339) (lf 1958091) (lf 1958091)) (node (lf 3342673) (lf 11140726822) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162463) (lf 990895284463042616) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 1080981565829988380) (lf 3825541159) (lf 3825541159)) (node (lf 13893197963) (lf 13825163342) (lf 13893197963) (lf 13893197963)) (node (lf 16175177933) (lf 6124994649384040972300) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624270987) (lf 126452763508764) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 1117005965339246622) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 9150666036628746534988) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 87970459942926) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83418980732527781374738436) (lf 14362386518) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279136281) (lf 125351037190188) (lf 66524279136281) (lf 66524279136281)) (node (lf 6107619359) (lf 9372026978707803340900) (lf 6107619359) (lf 6107619359)) (node (lf 1711436586065690684) (lf 8560172037099036901396) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10478020867438799962124) (lf 1117018059967332359) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 139650796044462) (lf 9372026952319524274228) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454243913) (lf 15235055652) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440941) (lf 14765211674) (lf 3440941) (lf 3440941)))) (node (node (node (lf 303109) (lf 3391851) (lf 12617121852) (lf 303109)) (node (lf 15637815465) (lf 1144050653250650140) (lf 15637815465) (lf 15637815465)) (node (lf 130306960629901) (lf 14362034262) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114734831) (lf 87970325725196) (lf 17114734831) (lf 17114734831))) (node (node (lf 81605370723245044590043142) (lf 139646903238700) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3959873587) (lf 126450683035678) (lf 3959873587) (lf 3959873587)) (node (lf 1108004270019068102) (lf 9371909873022863589454) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980549813) (lf 104463134605326) (lf 16980549813) (lf 16980549813))) (node (node (lf 117657945956486) (lf 16912523388) (lf 117657945956486) (lf 117657945956486)) (node (lf 94905178124558541550665770) (lf 117659421818926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890961569) (lf 15234859020) (lf 123709890961569) (lf 123709890961569)) (node (lf 140204511707326) (lf 7010483406417541988374) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 34636696870927) (lf 113254932398108) (lf 34636696870927) (lf 34636696870927)) (node (lf 55531042086981) (lf 1135019264605519926) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835899593) (lf 120958628094008) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277113) (lf 891800692518862880) (lf 3277113) (lf 3277113)))) (node (node (node (lf 598023) (lf 3375481) (lf 14765555780) (lf 598023)) (node (lf 26941055082509) (lf 117653515976734) (lf 26941055082509) (lf 26941055082509)) (node (lf 130855776895174) (lf 136354475212896) (lf 130855776895174) (lf 130855776895174)) (node (lf 132507192074417) (lf 7969849200743446724620) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288473613) (lf 98961684070407) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593337364) (lf 1080962874132037676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136904298930391) (lf 1144031961552699476) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114783959) (lf 5903651739295679725588) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563877015) (lf 1117005966212005966) (lf 14563877015) (lf 14563877015)) (node (lf 9224227823600260169882) (lf 112162266251316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280612) (lf 16845537300) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162383) (lf 104463671476246) (lf 3162383) (lf 3162383))) (node (node (lf 123156108083344) (lf 918833285130780700) (lf 123156108083344) (lf 123156108083344)) (node (lf 127008023060679) (lf 117660227125306) (lf 127008023060679) (lf 127008023060679)) (node (lf 909355) (lf 16845930564) (lf 909355) (lf 909355)) (node (lf 3227975) (lf 127554355527716) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646737) (lf 3383707) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 15301640222) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553901350691461164236816) (lf 139654620758136) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 111830139851395718072385586) (lf 6124994650483552600078) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5570207763) (lf 139646903238710) (lf 5570207763) (lf 5570207763)) (node (lf 9002839869819446395028) (lf 15301640236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16913268957) (lf 9372026971011221946454) (lf 16913268957) (lf 16913268957)) (node (lf 1121531563521802424) (lf 90169885884436) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 102264984453258) (lf 1080981567239487574) (lf 102264984453258) (lf 102264984453258)) (node (lf 16912982202) (lf 8855364995867386429492) (lf 16912982202) (lf 16912982202)) (node (lf 108203214782563847118798886) (lf 16845586458) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195163) (lf 990888685379911706) (lf 3195163) (lf 3195163))) (node (node (lf 1026913085091496068) (lf 16107044892) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047094345) (lf 1144016568389943354) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 5460875833932270125068) (lf 2056395) (lf 2056395)) (node (lf 3473749) (lf 103365904662576) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 891813886658396216) (lf 1597573)) (node (lf 7046766629) (lf 139646433181724) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 136353267253326) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 6493947545257412608012) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 245765) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215841098488869093392) (lf 6040485918) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 963883575726997582) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131093) (lf 91268994875406) (lf 8121131093) (lf 8121131093))) (node (node (lf 83572884127876) (lf 15033171973) (lf 83572884127876) (lf 83572884127876)) (node (lf 11511308765289750265880) (lf 1144040757645852716) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8523538511) (lf 9372063008604333998182) (lf 8523538511) (lf 8523538511)) (node (lf 139104127525053) (lf 118757188632596) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 18144022454287) (lf 1080990363332509798) (lf 18144022454287) (lf 18144022454287)) (node (lf 1597507) (lf 13690830902) (lf 1597507) (lf 1597507)) (node (lf 62129454227529) (lf 1130507971215212582) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457327) (lf 91270202834976) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1351813) (lf 3375473) (lf 107764890763326) (lf 1351813)) (node (lf 3020251171) (lf 112155286667294) (lf 3020251171) (lf 3020251171)) (node (lf 1062970472097464460) (lf 131955757547606) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911055) (lf 6789194529629104635916) (lf 16040911055) (lf 16040911055))) (node (node (lf 113811198697611) (lf 11678031918) (lf 113811198697611) (lf 113811198697611)) (node (lf 12148170915) (lf 1080987063388209182) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270018969750) (lf 1135020364117262414) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8121147479) (lf 107761669537806) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797335) (lf 17046683655) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 131953073193006) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709823844512) (lf 1130507969604599822) (lf 123709823844512) (lf 123709823844512)) (node (lf 3416479) (lf 91269531746326) (lf 3416479) (lf 3416479))) (node (node (lf 2080563215) (lf 123151745007644) (lf 2080563215) (lf 2080563215)) (node (lf 125907840311491) (lf 131948912214070) (lf 125907840311491) (lf 125907840311491)) (node (lf 9150666052579048063176) (lf 1022425979681292348) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440955) (lf 14765260832) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760605869320014184452) (lf 3473785) (lf 13288210502) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 927843783054671902) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130855776862350) (lf 131956697071716) (lf 130855776862350) (lf 130855776862350)) (node (lf 1085498367919587504) (lf 107761535320076) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5436219409) (lf 1035926879268028468) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740181) (lf 6040240172) (lf 101716973740181) (lf 101716973740181)) (node (lf 136904298930377) (lf 1080990361923141716) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543863466164312) (lf 7010456383720266088468) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416458905) (lf 117656670355540) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860085) (lf 12080332852) (lf 68723570860085) (lf 68723570860085)) (node (lf 134705812644037) (lf 1022425977131155478) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326223) (lf 14765178902) (lf 3326223) (lf 3326223))) (node (node (lf 3422855203) (lf 131948911968284) (lf 3422855203) (lf 3422855203)) (node (lf 8486430125394151096454) (lf 131953878499386) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133264657432618) (lf 811088) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440973) (lf 7231952430489609371686) (lf 3440973) (lf 3440973)))) (node (node (node (lf 7379454317793767374980) (lf 136348368306183) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 16912449566) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134467) (lf 9371873843126332932172) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 7305586271203111387150) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 12483354682) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 16912449580) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510305367) (lf 1080989262411497562) (lf 6510305367) (lf 6510305367)) (node (lf 2056315) (lf 6789194534027151147028) (lf 2056315) (lf 2056315))) (node (node (lf 102264984453258) (lf 1135024762902249558) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638576148527) (lf 8855401024664405458996) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805324288167) (lf 1022420480244023328) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522845) (lf 990895282449776666) (lf 3522845) (lf 3522845))) (node (node (lf 1368103) (lf 927853678659469340) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 13690896460) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 6789041407241773760524) (lf 7584194661) (lf 7584194661)) (node (lf 3178841) (lf 8560172052492199690288) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335435) (lf 3424613) (lf 12348686392) (lf 1335435)) (node (lf 11342766245) (lf 1080989262411497500) (lf 11342766245) (lf 11342766245)) (node (lf 12249124496039062568972) (lf 737364) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584210991) (lf 693631313797922828) (lf 7584210991) (lf 7584210991))) (node (node (lf 112709673787531) (lf 9060433950) (lf 112709673787531) (lf 112709673787531)) (node (lf 131953275027624) (lf 1026938369496236062) (lf 131953275027624) (lf 131953275027624)) (node (lf 103367511405016791359471638) (lf 1135020364117213262) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566517) (lf 6936804512115580141582) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 15435874309) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 98967723868206) (lf 101716906541208) (lf 101716906541208)) (node (lf 12913288357932333383710) (lf 1022398488668962828) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 1139548160517701820) (lf 5903651740395191353366) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 34636831121431) (lf 1144046255673950320) (lf 34636831121431) (lf 34636831121431)) (node (lf 14161584323) (lf 737334) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642313) (lf 1022421580829409328) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424565) (lf 96767761055776) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3482023) (lf 14765506622) (lf 319495)) (node (lf 12550791339) (lf 139646432804894) (lf 12550791339) (lf 12550791339)) (node (lf 5436465223) (lf 15033172058) (lf 5436465223) (lf 5436465223)) (node (lf 16040714415) (lf 990888684440387596) (lf 16040714415) (lf 16040714415))) (node (node (lf 927837190414786694) (lf 95666437832750) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 837768498751226002) (lf 1117018059967332382) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526426882133) (lf 9371954909019137376334) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800631) (lf 9530114062) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825410069) (lf 1026932874152804428) (lf 3825410069) (lf 3825410069)) (node (lf 103916399648939) (lf 927837186387722286) (lf 103916399648939) (lf 103916399648939)) (node (lf 811043) (lf 16845488142) (lf 811043) (lf 811043)) (node (lf 3178761) (lf 96767089967126) (lf 3178761) (lf 3178761))) (node (node (lf 53328528793629) (lf 102258474057756) (lf 53328528793629) (lf 53328528793629)) (node (lf 1026930679425286276) (lf 1144031961552699446) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052579047833768) (lf 15235252284) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3350935) (lf 91270471270436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384583) (lf 3375485) (lf 1802320) (lf 1384583)) (node (lf 1433647) (lf 1116994970222805022) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 131956831289446) (lf 62128917192783) (lf 62128917192783)) (node (lf 958563) (lf 14765096972) (lf 958563) (lf 958563))) (node (node (lf 10805715085) (lf 1144013269854748679) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447573) (lf 102260621656108) (lf 103916265447573) (lf 103916265447573)) (node (lf 1117015867454570648) (lf 1144050653250650196) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905775456441) (lf 6789122476433113088020) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 32437673631771) (lf 136348368306260) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661785629) (lf 136351522422836) (lf 33538661785629) (lf 33538661785629)) (node (lf 9003074085041039229124) (lf 1022405086678351898) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326229) (lf 6936696432321592819738) (lf 3326229) (lf 3326229))) (node (node (lf 12013854883) (lf 13690830876) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 9371864826031473524794) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 1044959922616074328) (lf 1941707) (lf 1941707)) (node (lf 3178833) (lf 7231979452087373643814) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1812062219) (lf 95666571690012) (lf 1812062219) (lf 1812062219)) (node (lf 105015105904783) (lf 1080976068271767582) (lf 105015105904783) (lf 105015105904783)) (node (lf 48933972369429) (lf 1144026463994593356) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023635) (lf 5903651735997144842254) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 1116994971095728186) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 1026933971449659436) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272591) (lf 1144052852273938522) (lf 6510272591) (lf 6510272591)) (node (lf 1007675) (lf 990888684977258516) (lf 1007675) (lf 1007675))) (node (node (lf 33537319477275) (lf 136348368306266) (lf 33537319477275) (lf 33537319477275)) (node (lf 69823216705583) (lf 9371954894725486215220) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870068535266394310) (lf 1044959918857977888) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277089) (lf 855768596964950042) (lf 3277089) (lf 3277089))) (node (node (lf 783718705347707014) (lf 963883575726948380) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1663051) (lf 125358016593996) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 6051198665889813790732) (lf 8389501029) (lf 8389501029)) (node (lf 3293529) (lf 120958090870832) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 286731) (lf 3473755) (lf 14765391920) (lf 286731)) (node (lf 1384489) (lf 131948912214044) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 139651667968076) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 990873291277369356) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624254603) (lf 1089564) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 1026933971449659422) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308436063486623764) (lf 9150611993433217990732) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1859795) (lf 6789122473134578204686) (lf 1859795) (lf 1859795))) (node (node (lf 46731190542357) (lf 688133) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772813353) (lf 117653784674348) (lf 31339772813353) (lf 31339772813353)) (node (lf 8523620383) (lf 9372081019704308629600) (lf 8523620383) (lf 8523620383)) (node (lf 1711436586065756268) (lf 103364025614356) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 33537319477269) (lf 1035953267547095140) (lf 33537319477269) (lf 33537319477269)) (node (lf 69823216607263) (lf 8855473082258443518004) (lf 69823216607263) (lf 69823216607263)) (node (lf 62129454243941) (lf 1022418281489170468) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260711) (lf 8560172040397571784730) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 107764756545596) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1144040757645852700) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629957) (lf 16643981396) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735087) (lf 6936696424625011425292) (lf 8523735087) (lf 8523735087))) (node (node (lf 43433863667727) (lf 117656670355500) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466419) (lf 1144031961552699422) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 8486466157483194499150) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114405) (lf 101164599672846) (lf 16712114405) (lf 16712114405))) (node (node (lf 84023517546408279848181766) (lf 16644087928) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1116994424494424216) (lf 112161863598126) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510223393) (lf 1130504670935449612) (lf 6510223393) (lf 6510223393)) (node (lf 140204511772910) (lf 6493974572352735019030) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 17044242358287) (lf 95660598870044) (lf 17044242358287) (lf 17044242358287)) (node (lf 46734412128323) (lf 16643981366) (lf 46734412128323) (lf 46734412128323)) (node (lf 132506789404873) (lf 846777891659677752) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424567) (lf 7305793446681575456800) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1630343) (lf 3506547) (lf 1044942872669454404) (lf 1630343)) (node (lf 26941055131661) (lf 1144013269854748702) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364581849158054887438) (lf 16912449626) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488510992464) (lf 101164465455116) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288473615) (lf 12080021509) (lf 3288473615) (lf 3288473615)) (node (lf 31339638464533) (lf 1144052852273938462) (lf 31339638464533) (lf 31339638464533)) (node (lf 103972048137830297584074776) (lf 9372081009808703979598) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130791) (lf 6789077440436839301140) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893333) (lf 113258623828046) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029098) (lf 8855401021365870575662) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 1022418280415428628) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 101165136543766) (lf 3326217) (lf 3326217))) (node (node (lf 10805772432) (lf 139646432804892) (lf 10805772432) (lf 10805772432)) (node (lf 98531217785703672605851654) (lf 112162668904506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892971) (lf 16845881406) (lf 892971) (lf 892971)) (node (lf 3342661) (lf 103365099356196) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646725) (lf 3506557) (lf 15571058792) (lf 1646725)) (node (lf 34637904994319) (lf 14362001438) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192777) (lf 138554572243056) (lf 62128917192777) (lf 62128917192777)) (node (lf 811091) (lf 81373390077966) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 125353251864630) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 14362001452) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 139103322218701) (lf 1144031961552732246) (lf 139103322218701) (lf 139103322218701)) (node (lf 136904835801273) (lf 6936714443421567451156) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 50031738740763) (lf 1026938369496236039) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685099188) (lf 8855355988668131672116) (lf 12685099188) (lf 12685099188)) (node (lf 1892455) (lf 1130507970409906202) (lf 1892455) (lf 1892455)) (node (lf 3293463) (lf 91269800181786) (lf 3293463) (lf 3293463))) (node (node (lf 125906229436579) (lf 15033171996) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416069) (lf 8855401027962940342330) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 1859804) (lf 1958059) (lf 1958059)) (node (lf 3375445) (lf 14765309990) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 8560136028093227171896) (lf 1138821)) (node (lf 7046766631) (lf 1144031961552699420) (lf 7046766631) (lf 7046766631)) (node (lf 927853687049044106) (lf 123159127523406) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16980484325) (lf 7010438364923710062604) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476885643) (lf 131950321729564) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688749) (lf 1135020364117164062) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106587159) (lf 9372026965513663807564) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007157) (lf 6936714440123032567822) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840614172431630340) (lf 737285) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279119913) (lf 131948912263212) (lf 66524279119913) (lf 66524279119913)) (node (lf 8523571279) (lf 9372063007504822370404) (lf 8523571279) (lf 8523571279)) (node (lf 14020088513050675347516) (lf 107762072190996) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478020865789331144716) (lf 1135032459349426276) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17047216314) (lf 9372080995515052818484) (lf 17047216314) (lf 17047216314)) (node (lf 62129454243881) (lf 1022413883576811558) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457325) (lf 127553684439066) (lf 3457325) (lf 3457325)))) (node (node (node (lf 565253) (lf 3457387) (lf 118759872987196) (lf 565253)) (node (lf 15637881001) (lf 1144052852273938460) (lf 15637881001) (lf 15637881001)) (node (lf 1062970472097464516) (lf 123159664394326) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194319) (lf 90169349013516) (lf 16175194319) (lf 16175194319))) (node (node (lf 81605370723245044522893318) (lf 139647037456428) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3691405347) (lf 131948912263198) (lf 3691405347) (lf 3691405347)) (node (lf 972895731106496662) (lf 1008919572671840334) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16443547829) (lf 7305793436785970806798) (lf 16443547829) (lf 16443547829))) (node (node (lf 117657878806662) (lf 16912539772) (lf 117657878806662) (lf 117657878806662)) (node (lf 94905178124558541550665754) (lf 11677679662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101296856) (lf 16845471756) (lf 15101296856) (lf 15101296856)) (node (lf 1148555360443678910) (lf 8560009908611962896406) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2080595983) (lf 5637390364) (lf 2080595983) (lf 2080595983)) (node (lf 97926090784102505085681668) (lf 1144026463994478646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136904835899561) (lf 15235219512) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309881) (lf 108862389141536) (lf 3309881) (lf 3309881)))) (node (node (node (lf 335889) (lf 3408249) (lf 127556503011396) (lf 335889)) (node (lf 33538393350157) (lf 6040240158) (lf 33538393350157) (lf 33538393350157)) (node (lf 113813011087502) (lf 138553498501216) (lf 113813011087502) (lf 113813011087502)) (node (lf 132507057856689) (lf 104463000387596) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5435957261) (lf 963869285229969460) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025196665124454420) (lf 1144013269854748716) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709622509721) (lf 131948912263252) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577781975) (lf 6493947549655459119124) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780629) (lf 1117005965339246599) (lf 10805780629) (lf 10805780629)) (node (lf 1548349) (lf 113261777895476) (lf 1548349) (lf 1548349)) (node (lf 107598678076771388835266596) (lf 1130488178931875862) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211535) (lf 107762206408726) (lf 3211535) (lf 3211535))) (node (node (lf 123156108083344) (lf 1035926877187244060) (lf 123156108083344) (lf 123156108083344)) (node (lf 118211393151171) (lf 12482986042) (lf 118211393151171) (lf 118211393151171)) (node (lf 811083) (lf 1022435875957178438) (lf 811083) (lf 811083)) (node (lf 3260743) (lf 6789194543922755797030) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384601) (lf 3408255) (lf 1384601) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 15435874334) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839167571) (lf 139654889193596) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 6789077437138304417806) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 139647037456438) (lf 1812127763) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 15435874348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 138553499295948) (lf 9372081014206750490710) (lf 138553499295948) (lf 138553499295948)) (node (lf 9187586568371679461560) (lf 6494001592850987663380) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10403070090) (lf 1117010364258517078) (lf 10403070090) (lf 10403070090)) (node (lf 138551150198964) (lf 9371873829932193398836) (lf 138551150198964) (lf 138551150198964)) (node (lf 108203214782563297027211302) (lf 1022407286104293408) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375389) (lf 96767358402586) (lf 3375389) (lf 3375389))) (node (node (lf 8412526037914533249156) (lf 16643981340) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047159881) (lf 9298185936127558189114) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 5903597691702104670220) (lf 1663147) (lf 1663147)) (node (lf 3490133) (lf 104465416306736) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 7969885253729721565240) (lf 1138823)) (node (lf 3825606697) (lf 1080987063388209180) (lf 3825606697) (lf 3825606697)) (node (lf 59928820162573) (lf 138552290541646) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584211047) (lf 6789095450437302304780) (lf 7584211047) (lf 7584211047))) (node (node (lf 80999653353768227677749252) (lf 1089566) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030849705) (lf 131948912214046) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839151127) (lf 1026933971449708622) (lf 5839151127) (lf 5839151127)) (node (lf 8121131061) (lf 792711605111881742) (lf 8121131061) (lf 8121131061))) (node (node (lf 810731505810817156) (lf 15033171975) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511308765289616048152) (lf 1144046255204073516) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 5839118367) (lf 9372081023002843512934) (lf 5839118367) (lf 5839118367)) (node (lf 1139548161054703836) (lf 1044956069761974292) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 34636831121435) (lf 1135033558861054054) (lf 34636831121435) (lf 34636831121435)) (node (lf 4765294659) (lf 13825065014) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227497) (lf 91266109538342) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211569) (lf 6936768493214165762080) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1613957) (lf 3408241) (lf 108864402407486) (lf 1613957)) (node (lf 3959791659) (lf 117653515894814) (lf 3959791659) (lf 3959791659)) (node (lf 8707854107422429315212) (lf 136353804124246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 6936768482219049484300) (lf 16040911023) (lf 16040911023))) (node (node (lf 783705509597364358) (lf 918829990421299246) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170899) (lf 1144037459110920222) (lf 12148170899) (lf 12148170899)) (node (lf 1108003719927611542) (lf 1144027563506221134) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147447) (lf 990900779202691086) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825410071) (lf 17046757502) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559987) (lf 136351119769646) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859683) (lf 78071970005006) (lf 1859683) (lf 1859683)) (node (lf 3449251) (lf 6789194535126662774806) (lf 3449251) (lf 3449251))) (node (node (lf 4228112407) (lf 126450682544156) (lf 4228112407) (lf 4228112407)) (node (lf 125907840344261) (lf 139646433132598) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150666052579048063144) (lf 124807186874428) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473723) (lf 127554087092256) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1106053) (lf 3506553) (lf 14765572166) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 102260219002910) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750412365) (lf 136354743648356) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507124990128) (lf 108861046964236) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 9731956877) (lf 1080962875541815348) (lf 9731956877) (lf 9731956877)) (node (lf 103915996995749) (lf 139646432886828) (lf 103915996995749) (lf 103915996995749)) (node (lf 136904298930329) (lf 1117019159478976596) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496543863466164280) (lf 693635711844433940) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563942553) (lf 125351037140999) (lf 14563942553) (lf 14563942553)) (node (lf 33539064438813) (lf 123157382692916) (lf 33539064438813) (lf 33539064438813)) (node (lf 134705812644005) (lf 1022435872735952918) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195157) (lf 127553416003606) (lf 3195157) (lf 3195157))) (node (node (lf 11208532131) (lf 12482723868) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 136351925076026) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958125) (lf 1859664) (lf 1958125) (lf 1958125)) (node (lf 3457357) (lf 8560118003799113007142) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1006739467) (lf 2013495303) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 17046683678) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 1144026463994544204) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 675618014800035854) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 918836587491065914) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930791) (lf 17046683692) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510305359) (lf 1135032458745249882) (lf 6510305359) (lf 6510305359)) (node (lf 1024123) (lf 6936768486617095995412) (lf 1024123) (lf 1024123))) (node (node (lf 102264984453258) (lf 1144031962157006934) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638576148511) (lf 9371909858729212428340) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108608413863) (lf 1130507970812559392) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178785) (lf 103364428267546) (lf 3178785) (lf 3178785))) (node (node (lf 56628540203047) (lf 1008918473160097820) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270277) (lf 117661435084876) (lf 14564270277) (lf 14564270277)) (node (lf 8389533805) (lf 78074720927756) (lf 8389533805) (lf 8389533805)) (node (lf 3211609) (lf 107763951239216) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1597579) (lf 3457381) (lf 14765457464) (lf 1597579)) (node (lf 11879653543) (lf 1117018059967332380) (lf 11879653543) (lf 11879653543)) (node (lf 12249124497688531337228) (lf 15033172052) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523735143) (lf 84671790792716) (lf 8523735143) (lf 8523735143))) (node (node (lf 79174300680324) (lf 95666437472300) (lf 79174300680324) (lf 79174300680324)) (node (lf 1080961229026295952) (lf 1035945568885194782) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441748167) (lf 1144027563506171982) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564565) (lf 7010591488410552565774) (lf 7852564565) (lf 7852564565))) (node (node (lf 47832447049751) (lf 15436128358) (lf 47832447049751) (lf 47832447049751)) (node (lf 136351858458792) (lf 11677384750) (lf 136351858458792) (lf 136351858458792)) (node (lf 12913288357932064948254) (lf 1022399588180606988) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 9335178535360133824700) (lf 6493947550754970746902) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2214846487) (lf 1144050653720461432) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 15033172022) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642281) (lf 11811971120) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473717) (lf 101165807632416) (lf 3473717) (lf 3473717)))) (node (node (node (lf 581639) (lf 3359091) (lf 127556100358206) (lf 581639)) (node (lf 11745452171) (lf 11677319198) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 15301640282) (lf 44535523106831) (lf 44535523106831)) (node (lf 1974385) (lf 96766418878476) (lf 1974385) (lf 1974385))) (node (node (lf 927837190347636870) (lf 1035923580733145134) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1482805) (lf 1144039658134208542) (lf 1482805) (lf 1482805)) (node (lf 48934106603545) (lf 8486529207877977800782) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986798679) (lf 118756785979406) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893717) (lf 1080976069681348684) (lf 5972893717) (lf 5972893717)) (node (lf 103916399648923) (lf 7896134300734210031662) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876195) (lf 1022401787740766228) (lf 1876195) (lf 1876195)) (node (lf 3211529) (lf 6936804516513626652694) (lf 3211529) (lf 3211529))) (node (node (lf 10625473221738958618640) (lf 360476) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1026932878649892996) (lf 139646433181750) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9150666052578913616040) (lf 12617474108) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3547567) (lf 990888686051000356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646727) (lf 3391869) (lf 15570108496) (lf 1646727)) (node (lf 26941189349415) (lf 1144016568389681182) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434513) (lf 136354877866086) (lf 62127843434513) (lf 62127843434513)) (node (lf 958515) (lf 127552744914956) (lf 958515) (lf 958515))) (node (node (lf 11879456909) (lf 102263507337270) (lf 11879456909) (lf 11879456909)) (node (lf 101716973625493) (lf 1144016568389681196) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117012018962432152) (lf 1144052852273938516) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905775325369) (lf 6936696429023057936404) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 50029859676187) (lf 136347495596039) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570810925) (lf 138550545711156) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074085041039229092) (lf 1130491477735243802) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162391) (lf 7010483408616565243930) (lf 3162391) (lf 3162391))) (node (node (lf 1351717) (lf 13825064988) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 7896134307331279798330) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 14496325720) (lf 1941675) (lf 1941675)) (node (lf 3211601) (lf 104464745218086) (lf 3211601) (lf 3211601)))) (node (node (node (lf 5033287691) (lf 98959536390151) (lf 5033287691) (lf 5033287691)) (node (lf 105015105872015) (lf 1144026463994478622) (lf 105015105872015) (lf 105015105872015)) (node (lf 46734814781461) (lf 8412724216084984234060) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023603) (lf 6493947546356924235790) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 13690830853) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1135020364117164076) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523620439) (lf 8486529217773582450784) (lf 8523620439) (lf 8523620439)) (node (lf 2072827) (lf 96766955749396) (lf 2072827) (lf 2072827))) (node (node (lf 15944730714125) (lf 138547525812314) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705567) (lf 8486529193584326639668) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076870068535266394278) (lf 10738229280) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326241) (lf 7969849208440028119066) (lf 3326241) (lf 3326241))) (node (node (lf 8486285992611741450374) (lf 113255738097692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 126457528238156) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 6493920523659648335884) (lf 7315693645) (lf 7315693645)) (node (lf 3342681) (lf 1044931877553176624) (lf 3342681) (lf 3342681)))))))
set_option maxRecDepth 524288 in
private def p26662 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x143c6514ce1995e14546704cf799ce13f465b4ca189fe140c6504cf198a230f42858c2e925f178c497865699cb1c048514cc7829a04a23a4d0bb0e9132ee35c86c117891e9e42987a6996b1a84421c853108619b2627c84b0ff128863bb89a390b21d324bac84b0ef524be4c985b3129619e433889a30dda313c497806902aa052c3818a2112ea0a6a510ca2117b125d66e382790d0619e42f685e30962114c61c84ff0a2a14cc65d492f8b6619e462786830bda178c497829900ea429402184b312e924be2d985a5189e1c0c5ec892f1b2a31845d4837d19ed313e3808c6e9347264c2d98701189e268c683870119fa17b42f184f709ea331c677844d08a6134c06d90a49347252c4c985b30e02313c4d18cfd0bda178c26b84cd00ea33bc06d84530a12331a627c9930b66252c2f685e3189e135c266897499571f7c4bfc85b0e9125d64bf850b0a1e25d4655807501b6114a4bfc97f19ca01d428a80db08a632d2627c9930b66252c2f685e3189e33c44bf850309fe32d4672845309a6036c03a4c4f89f2313a6cac07505322ce2658c157194b038403a4a2186f22ea2340c5e30d0226262d586509297178c49ec5b10ca11a063408dc1127a1c0c5e8493d98b20d6c4f446818ce219e451086eb0b4a16c42d986ed0d02178c6ca91270cae24f42669124927b24f42f685e3194a01d48528041131225a46e984510786252a652cddb0bda178c06d8d3d08a6110c6528cb0a257149c6ed51298e92216c3b051278ce219e451086ed09ae44962768de89b2b1a043808c5a994b142c2878ca499ef07dc3808703071a33da68dc7810e7d33de1018d948e8701543a187fa94431a044c98d1b14420d3c67b4d6d9ada1d02891c7f91adb212c3f04cf78dce16942c286f518a633dc436885d22421c3267bc70118b61ae430f8c3f0d0619e4411856b0782142c2568c30927b376c2f68037006210cc6e68d2f082a24f24c9c5e30ca11e0e4258782932326444c980748d031c0c340836897df056403a4a2199ee1c0c5f78a2102ca35b40b9c70302e305cc00d8170a24331643028aec8d031a0433c86a90b561bac16d855ea23f0f4426784af029214ca204c23706b20cc215dc2bb05721022873c7010c76439a3ddc7bb0f7e202a88ec7010d9618cc39447f390a61fca84ec6fd02ca427288dc7bf0f7544663d49117907a20a2867c6fd06f2433a88ac6fd055a0ddc1965113a1162172888c0730549443e1e18dd0a21b036c05c510b878615aa884c607012a4222883c095075a1072882c405085d440e1fc80748ed71ddc42c876aa2031df487fc74300a91eae42587aa8f5f20443d750fd8e060e2439650fb8aee16ea39dc73b0f1543e63068650905f20bc2ea50f78c5a1c9a42fc6cd0e4d1cd639a885e902b08f42f848018e0608f41c4863b0e5e19fc1a6473990da200226ec62d0e59136639c8814896b03e409742a189b201c426e429d854201ac14e44af896a19f425747238c4e1be435e83830e4543d6206840b004d43ce37c870721e321ac87650ef87a21132876c6f90d72187c39150eb8a7615ba874c5410c6a0f4436785828e23180c34d8710a1cf0e2439450e5844608742af50e38a8215140ff482b8e7620ac2ea48098e722022401c861100510262048407004d4386011816e874702441d18101004d437e2c3856c904f209c43850dd8a86151401350db90ca1f5e41e87d68e3b139c309871ca1b317ec22c83ff012a106a868c649106b217c43088368f2717ec86886490f2621b441a50d78c32435637c8722a1a73e9478481851c9d432611e828690d74324435482790a6209a868c233051e09b2867c2ad06594336400886d0fa5432e40090c990da2172863c83d0f2943160fe863704011eb618a80550f5a1d0e4198742a1870e641ea42f1806a08740eb81ee85cf0b9c33b82f0a18303840e750bf808a087c13a81fca17b1d5c85dc85b0ef103de06581be81eb03dc07a868ca1730acc1a350b780661aa408d50b58066054403a50b38aee0fd48544fad83ae07b27d4c047073e10141e94fa79f4e0f841ef8fa89f4f3eb41f38fa6a16318d4857c4050be142a602290a8a15b01141108074822703cc0894797871618ec1c742958f2e0a52855c06d00d60164854c201004a0f5a853c155038d429602383f500e93ede7db86451f61428e381838e905b0b6c18e466581ba071a04fc031013d198e33486650cc617542b6882d10c220923cbc7970f03216c3c050a1843a01140eb82008f9321643e4509f8e762174387509d866619ac272509b81be028284cc1e106ba1cda84bc6ff0c1e1aac38c5095a12a1c3c42e873b0f6220fc19685d10cd942562e185c70cda0cb4849c84310a61ed2848c0f102311cde1d6869f012a14e42a7881d0e6e1e343ea908fa0e6174c20e508d80d2136a845c86d0f61422622b83ff083541ce3039072a0e314e4350860120e1421e15982eea10b200423883ad0e761f9c24250838a7e1572840c76310961d4283fc1df051a095283ec6f906fe05741ab8237066141ee1fb86e8a0f31a74302835f0e1141de437907590c21eca839c09504b141c60f0854ea0df161436b506d8e9a21643ee432189821b6218fc32100de0c7a835c2ad066541a61cc83f10d4e0ef20e5c86d10d507260e48069039516de034806f054916d62da80730b6d) (q (ReplayFast.packedGroup 6 0x153e29c854ea133181c84c512d808244b2663c043198d1ca63808728a21b0104886477f8a821dfa89ec60d1c3109be306826e86d31bfc1b444dd8e02137287bc70121ed43f631d90fc90bf1c0442f50c5808a431289dc0df013d439629f90e4a187011c86144b5808612d238ec6ff0e3942e638190b89f5b08747d650b3844642ca089c033022544e6041809e83fb01140fe41ff808a07fa100c04504010816022820487af011c1eb43db808e0f6a1eac04707a90f4e02383d287b3011c1ec472b8e021caa396c7010e591c9e38087268e5f1c043974203808a080a0f6c03503d90d36381834c8e371bfc38d40a38062028a050c031014104660198118822b00cc08a40bb808202ea05fc041017d160e2a08582a12300cc848412b808604aa097c043025d04b6021812c817b010405e40b7808202da05cc0410171029601880a4822f00cc08b4129808604a208dc0330235157e29f855e8ac714fc2b145818a8216022bfc5410afd15f62a0857c83d700d40f541f3806a07ca0f7c03503dd07c601a81f0877700dc1dd43b9806e0ee21dec03707790efe01b83be868f1c0c1a343498e060d221a5c703069541e637b90788ac314fc2b045658a7e159238fc6ff0e3d1c6637f87188e2f1bfc38b47418c121d02834c03720d1092e127824b1c5d44de05b808b011a17c289acc6716720a3c57a51339c163b140bf8f1ca25f1a34081912e848717ac12182410d1a44c623a8477004d44be2f585e901264372896c08d017144ae29f855f0dd6089c7dd42558c02078412a43a18742449e02384aea1e301d4852804108a941ee75682651fbd1576353907b0ab9438e7b7817b1c7d1bce78081791ee50e8636484af09620e841ea46f18de219bc379509382ae073a477c4d511dd3f760a6814b0dd93ef633f86771f771ba4375815906393ee63178ddb880a114a6e3c017003205ba49ec62f127936c637b8db08f6314ec31186c103ee15b239dc73b0f61363e33a84a10dd9349634c85fd0e131bdc38447b38a823ee202bc92d0dee00dc3a0836900ae246c45285fd0d3223843d988f3046e0d646928729126636c486747298d8a1ca2692c2ad114a0d6411b80370e82246c34c85fd0dee0dcc6e348298f2a24ca3d9c79512661ea636290e68f2b376c44b478f907a1e3a387cfc71e0e0b1c808426f806200dc21c405780ae019413790e30a8201840188035116a247c470829b114a07dc6c78d25049a36122b7c17f1ab909be49680370e8200cc02b8013006a01941b48fbd21261c84137891b116a23cc46485390c4e08ec1be81fd11c20e347dc86bd055a247c0fb8fdd1f7615242b688251052218441e87b30f52433c180834f060a0b9a137d0930dee00dc3a0806100ae004c032891b116a232429c85fd0d32189c87881fd11c20d3c7dc86bd07060a6c452891f046607dc3878865107a1e54414826f0ade15b42228585120618bc32950f1806600d43549086a13f3d6476d817f1c453ef601b874100ae004c03281fd1f723ef284dc62f08a93ef648d88e1116a247c0fb805700ca004c0fe8035114a07847de470b8dee1c2a849c9330d8a43da7dcc5a50d8e1dfa7aecee51c4f38b40bf8f649c3318bc32b4de38c56194a6edc51312211f6e41e87da9ba73734713817f1eb937360bc81851c31371e1968db1a13e1ec26cdc6f721e21c226c1c49f0d1935b637e823b06ea0cb240fc2cb0f3f207c41e879e9ab7179c32b4d4da18e1eda67ed0930cd9264e67e8054929709cc13c834c929300dc827492f8c5e1942394c62d0e51238e01a80371f723f5c2a48fd48eff18ac2bf474d8d92133437447418a7e1a9c2d5855c8deb20f440f436986d200c401b85ed086600c401b89011bb6373420a8d2e8d0b1c04381827907211a061c28b908cf3187c2b5467190961d0402a45e38fca07043de877e899311ac6b6805486d3252433886791296264c2d985e30cae1a0449788e31ab616942c286f50d0a18fc6c184c90dce1d3403a81531a9a0da268dc0551a36078a6a6c6990bfa14e417682eb03be0d3c2a687090ff32074429886286d31c0c1b490bb1b811d366d881411bb6034c06f80db053234bc69e807700721fe4055874d10b21ddc89581c28ff31c0438181a10722371a264cddb0ce219e46ad8d8301a61b443768de307d6050c294846b0fc2212c3fc84c9098e12346cd83d700460e646e684811a9a054408a4d9b8922374a4a4c6710cf2252c4c985b30bc6195c4718d5b0b4a18fc368843b1bb6360c06991270dda378c0a185291b36376c6f183eb08761a0c33c848d098e1fe442587e108da426c4a484b301b6052c03a509b88220f54861801f1b9a105484d8d2ea24f376c89384d300ea036c2218d3ca24f376c21d8d9b87b210f46e94d5b996223943764ca58fea1d7e42c875e91df135c03a48e582aa3292471c5e30bda0104023845111c61b9c472894911dd210643088410cd925266ed8dd3087e34f2477c6830086011c33c84b31292378c24a8dd291cb010c6ad48e38bda01042f1804708a2010c38088e31ab6239417d8db091cb01146cd48e391ca238c28788eea17742ec56c8355159542ee1ac835f1695428e0e0897592ea1d8a6cac7f70eaf216c3ab4cfd92fe1cfa0e2c77b038933a607381229947328c27a84f709f232b2651cca3197a14246744ca38a16) (ReplayFast.packedGroup 6 0x49c60ab84e0a4df161c1d8526d8dce16f2935c0f9198d49a606e9092a4cf323c08a84e30d5203d2922c5f72489499603982a281ff03fc041833f02e9498e88b87468aa315441dd526181fe1a3292fc21d03f949762ac85bea4b712940955259891a136a92bc0f3022949562ac83bca4a7020c050525180ee02ac04c924f92fe1d3a926c10b2436048a925c08101ae02e2924c6610cd241de86a90770659491e11281eea48b43443835243844e07b2920c19b026a48e407787510ec6048a881c037220548fe2e090d4a47b1d144264851855a214291dc0c7018a3e6a91cc07d015548de06980c91d0948d63178452a46709e41c9468581b609e4342884aa45b01ac916523182960c92917d17b0e15209e35c90ed104e19e2916c069064948ae038832490b70fc442d522986ae272a913d22706a20d4c4df522795b20d744eb43b7a1060edc42d522584f2036c14d4b098bfa181458451ab86c226fa1a4c34b23560d22647c15302352c5e66d8c8f171a343484c8b16832302540c8522388de121a910c0dd0149487e0a4812ca43b036405e521b8eae1d8290cc6350be1485e041816ea42b069c74552138f3a0b32908c6ad06ca0acc38c85df0695483e08482cca41b0aa48e9520b842a43fa904c363240f1a6c8b252058bfe153a901c06905450ac6158873ca403100420e51ff821212223b7c7390edd47f60808479003e05ba430c53910c147ee35286e8a3f303e409551f78bce0d328f7c37f17a92dc635191ef16e147d631a86cf07a215f28f9c3fb0b7d47c60f086a10a9947be34f8b80a3db1a6c38551eb8d5a1c628f4c6a50dd9479e3598842a3cb059c19951e383c20b2a2a7c3ad0a9d478619f868ca3bf43d42f84853880a214a8eec6af21051dce3538772a3b71b1439551d98102009a8ebc6050e0d47563638582a3071a748c15119a2320c028e9c53b0d82210a430c62910c147462c2857ea39f1d1442e5101a20206fa8e6c6912285472e156832ea39306f47b251c7829a04b28e2c0dd08651e8e3d1866ca38701b40e651c182aa0c928dfc15d065d46f615982eaa3770cec0b851b9829204a28dbc7570e7946d62e28706866308dc19851b38c7a17c28d8c46f090946be19d838ea35b0acc34651ab847a0e4a8d4c86f234f1cd438351a58bfa1a64383408b811602fa8d1c085013d465e0aa80748ee71b1c8cb418d8ee606328d0c5a30dd1467e1ce83b8a33b1b2c8cdc6330e4d46663df87e0857b007415e51978b4646362be85810bae18dc872918d03f946562c284b90da9464e435870883b7076c0f551918e12463e3f78866a31b075c2af518b875a121420c91898fae1fb28c3c4e722b146161e0844ca3070d8438451818c1e1aac38b4847908e1b542d6c7e3109915762d6855c876f18441db9082a2b7183c8ad517f811202da8bec6a522160fec376517b8e6a213a8bcc0f922ef052c0944dcd9b9a45d601183d4a2e71a4c2c486d6a2e308ac18e516f847a0d1a8b6c089017d45ae07a8116a2d316246c7c5ff1b1d459e8658708a2cb18143845163875a41328b0c60f2105457e092915d8ebe1cca8adc6ab210545663098716a21b02248865157811202e28aac52d0de1454e202844ca2a318ec8a7c6c50e4d453631d885ea29718ec39651498a96451e24287ef104145162758716a287180c38351418c72217a89fce8d033a39ea3d6c2170f5944de11281f2a2171a9437550ef845a16e284ec7eb1009425607c8128a0d71a5426086d49b9b12bc25684770251363e1d6854a99d308b42de494b8d8a239631c872690db036c05e4861846620ba227c5e5089d216e1cc83d690b312f436a48538c6a43ba428c6f72129212e02091369093100484e4793851e1e4a2aec53f0ab9211e35f910a8e6f181c39b48458cfa363a41fc703129520f60c38dcc907700ec67446798a7619e2419c22b11c9102637e84089063052c18e482d844e20b2411c0df05490cc637e83308a9714e42a5410b8056042a2b5c53b0ad5079601681e483c700b40f143b1805e0ec21d7c02f075d0ece01783b2812f00a404b40998052026204dc0290135049601d8124824700ec09141278076049a090c03b0241043e015810e815300e405440ab807202aa057c039015d02b601c80ac83f700f40fd41f9807a07e2088c02b02210436015810c90371bf483543c7807e0f1a1e4c03f07910f1601f83c4879700fc1e5456d8a7615b23f4c8610fd1205e430881a8e8b21b43a247e390da208a3e2c8330f891e1e41987868ea720cc3a947cf90661f8a3e6c8330f9d1cc642587308f87212c3e1478590961e123b1c84b0ec51d6642587588f7f212c3e647a38f7e1e8a3c8c7bf0f211dd63df87748fdf205c3f747d9902e1f623b9c8170ee520be41e882e903b20f441d481390a621423cec8530f391fae42987ea9023214c40e47bd8f7a204a3e3c7bd0f8d1ffe3de87fe8fcb1ef43f247d18f7a1f423c4c8110f110ac642d82b08f83216c3e0476d90b61db2406c859101919b6424866c8f33211c3364747908a19b23a2c83f0cd9175641885d485631e6415840558e8e015239fc74500a91cf639f80548e671cf402a400d8e660032398c7310019437e30b853b21bd0cb637e832c866b1bf419a432f8dfa0cba199c6fd06651c1e37b87068e1b1bdc38644e58df613922a6c5390a99))) (q (q (ReplayFast.packedGroup 6 0x496e1158324a293263408a50fb83123472855c765024542460358069064d34f60a481c699b3053c08d4cd78b0e3192669c53f0a823364669858719ad34ee09c84931a0b048c65284c4864712441914d0181e6046267fc58718bd286e2c5859314352e2e2c38b8a99c327744f083ad13d11d263a481c094531ddc3af8120944b0c244e946e38a7e15143714a23944633fc2c98d04944716242c58d00943f422c3cd498d803602824c2c1350245260e0ac832692e337ac6f086d31b5d259e1fd85ba92bf288c2c48a1c92af174c27241ef8a7e151411481ee925317fc1d6914891b3372c2408de091a714fc2a183bc90fb25fc04b487b90f621f403a48cd9bc2375c2948d8090eb13e462247ff943e28a42c38a248f8b054408d432f90de41d4197475d8a7e150402f805d0b711d0e33892ec8dc7089c0f7457b8e42328c67045798a7e1504038806f0b71156e03581ce8aab186435890d4879b0fd42bd40038076000c73d43b38e861312191c3eb0a4610f41e282e5a33211a2110c7cd0ff501360a6925a80970534252804987e6137a001c049007e3ae411084a51d7e0f341728e6700063ad4834839909561abc2aa855b1d85000e1728e67007e3ae411084a51d7e1234024803d1d2a120400188cd00960ecc2a382f11d2215241638ec31d4e1b8c191404b8a463af2001c481091a000c000804b009a0afc356810f0eb61d743e287ff075e1314208852109e63b02172c3cd007e3ae411084a51d7e012401e8e9521220b9417186a90d5e3a4475384ab1d6a15e4761857b844643ea2bcc6d30a922632255c39907790f3601f8eb90442129475f848d009200f474a8073079a0fd41f890a104023b0c75e8eb51d220084291854907661204733909125061abc29989828767000c025804d098a0ecc3e287fa8443012401e8e95007e3ae48598ec304423afc2bc807100e60fc40958eb5004203c41008e67095612044af86d3064a3a9a2bcc2211d7e00fc75c803d1d2a42cc7618579025605240a58ea70de21b4c4af8971097614cc4c24579809200fc75c8023004203c41eb8e670956156c35783bd1d6a12044af89570da6152475382e11d21156e024803d1d2a0c8c75386d312be236424082c71d6a3a442ad83bc895700fc75c803d1d2a15e433786a920d21a9c9718eb51d2212042a48956844300fc75c803d1d2a42cc7618049029a0fcc09584df01e21aa483486e50d4e399c75a8ea705e23a44163854911a5012601e8e95007e3ae469e8d3b0092053425283f30256008c949857b07ad012601e8e950092088411186f11d4e3afc4948ec2809334ec69e803f1d7200f474a80491d1a05242558ea710ea04ac01092930af6080243ac03d1d2a052401f8eb91a7a34ec25481dd04024b9c19244ab80923a340a4803d1d2a00fc75c8d3d1a7621d44b384ab13434a4c0944967825642ac2bd929290eb01247468149007a3a5401f8eb91a7a34ec43a820100420774254812a90eb3afc01e8e95007e3ae40218d3d1a7615dc2bd92e71d864a4c369812b10ea0f3403a44a9895212ac34640499d7e00f474a803f1d7234f469d8967095212ac34681dd0092080411182211d861ba475389298da624a2024c03f1d7234ec69e84ab2526123475f8525007a3a541e8857725ce467476180490da645dc753494f8ef21d5c08540498092012c02689a1098e253c627851b25d9259e01e8e95007e3ae44b3857b25d54bb63bd81c2a5d734ec69e9293025d259e75f803d1d2a00fc75c885b1d6a4bac85090b31d22158c761854912ae259c25e898ca5d742cc975814b0de14bae09590b300421bc41108200a5d303c40a3812aa5cf15dc2bd86e8a5cb075c0f552e383de0bc4114857ea5c315941149082a5bf054c08952a38d264a8a96ec0df08654b6e06c917ea5b3038484952d78d7a435296ac22703e54b4e31585a50ca144ae35385ab225547ae305865b86ca47aa32cc65b0bae1962968c70722f61b52967c2a90d861d12966c3d123ea4b2425b8583198e088c965c02103f9211e30d853b0b16211a3f1c7e310b94b261e886cf0959071633881c4a58f164c36a50b18a8242c2962d11b10e64352961c2250535205e40b86d4a5831b542d6856aa57f43542e6832ca57b1e744098843059a11f436c48398dae204c41c52bb8b424ae63158650a56f18b442f52b590561e2a3a3c82f0e8d4ace8cf83b9073212b2958c6f5100d4abe2a584190fb31f6441052ad845207ca955c3f9077d4aa61548744a54f0c1425c86eca54b0acc84382e902a20452951c5930a95205e40b884ea543072c86a529f8ad2419a94ec69b0e0d4a6e94b8cc6a53316cc02b8074a52f03ec07e92198dc21b6c3464fa987ae0f4c7d492188dbf052c37286df252b04ac949c0fd01f61a32948c08101ae027a947c7d10ea94a3606c81c6a5171204944c0e7021d47562eb85e5086510e62dc91d50b7d10c621c85dd08614a1e21684250be1178e06985e308d14a1615c824106954a0e0a781148647052c1108322a15f0ef41dc8611215d4a0601480cf0e6549fe0aa80d9220515461fc860d0aa149f630485baa4f71abc2b247698fa21da222ac481072e0eba227c44f08a949e62de806f09c1480e0379202a4ef048400581f8a4e30fd41ec51c382ae470c93852758bae179421a52738a42073a3e3c7c70eb9) (ReplayFast.packedGroup 6 0x36c15253738d2a4dca9e8c56525c207aa9e7c60d0c5e10147dc844d252212ac21945d588021754417911b100e2122921c08301451c7e273871e9a930acc6a480f3210e490c1754d4985664a940f6806f044e35229e6c5850c91472e11e90b899fb0ab40b3847319fa472a9e5c28d0cb14f262fe86990a994456384911322294f1e9e0928484ab08cc12a53c58d8a1cba9e1c5890f614f0600e802102dd4ad61478233256a095a41cc8390c914c861af8233051e41e412a87918f2221a28c9d19321a9333e54b8513199d446636081f72232161c3d84cd18b26334294cc3090d6e1b5a8d4c5b1253137e62fb91a8908f04ec6fc42d5819e4c820a8c15105a91afe35f88468dbf150436f42438e06090a962c6bd25894e661f59398a3631a6c8d85081834e4202851c0ef21454d5609a9354a4f30fec93c43b78c220eda924c5c924911e4e30e8792a76b0ab49da52d78c324b5a9d3c3e3274d044609e811084b704f412d530981924c22985c0c926154bfe09c92fea4a3030c928527f845e49fa22ac3e308a94a2e09c928aa4db08bc936522986a248a28d5c35f235545ce3599172a77f0fdc26f53ad81be4eb29a7c229269d4976114925c8aef088c2bb530f87ee4c3a9dec6cd21cd4a8e2fa92a2a577182495d53bb844a07b291dc0c9247548de06a9236907704cc41d46798d7219e29d4c0d727514ee60a79256800700e400144ab87e212aa9dbc3f711a50da62ed8368a1870fc48614fad806a3eb2962c379258a433a9dac23706f20cb28d4d1a925ad0ad615b82b4821b04fc08653b38d8a43da9d8c7bb066517062e085c720ed4ebe1fd84e297df08ac5f753ad844a0a929d5c22503d51e9642087a506010b8e0a8811b05c64c6a9b4c3b926d20ef238fc6130e3d4d3e1fc934ea7530204925863d016d08862488523274e088426253a7892210f41e245818d9e16029d2c03b027219c28eec1eb23ba07b29d1c07300da0a6c31882a4a7431a9c2af539f8c5e0a8a9cec62f0caa4e6e2ee8452a733148c2218468a72f4d3408a539581be44e29c9c0db22fd41b6836846882230b1c088439b87360ee2047c091011e17c29c8c411267143968728200856b0ad4013525f83ae497a9c7c62f080a18342f8538d8c06100420c51ad8e0646b287ac2b5056e43d29c5c60d080a3ee49c4c273270f036c425538587fe10629c1c6a5230d4e068c182a9239d4dfe33a867d0dd9211625786c9108a12b29beccad154e2a442848ab2995b4df4656851119cd4df628b850d196d4dee380863b0e4e19ec2f85307829e071a840d30701de4202144c9a30ebe02ac002812085030a242f38280968718e431d863316854de629d861710554dde437907523954dd606c9156a6e71afc25e8846a6530f9c1cb843d26514c8698c843d26411fee87f87fb098d4dc61dc9339073611329b7c0d303894db6304855ea4c30404930536b80ee4daa2adc06f0ab54dae0618098a6d318442af5367872e4cc29b2c43d26614d8e037806b038d4d8601783e721fd1d263a48098a6bf0fcc03a530980fa4c22989c17b0052034c09a9312a6bb1044234535b82aa0c729acd0ff26af1df40e0535582f2064c0e0499382fe01e4067899326694d4e3b483c8a1034204090535182ae4c0a9a7c5590b754d3600d809e8aef15dc100494f929e07029a5c15906494d264ba81c2a68f05fc999534587f20ef29a1c3f507ad4d0606e842901414cfe0ac86e707f6137a514ca29037d4cf606e80a0a17b042c85e81bea677037404f533987320fc41dc533787ee136a99ac0cf082a0262999c07901314c863f087df0f7e25fc990933187c20f12851c1350326428c091532f8f5e1d9a996c077018602aa995c08101ae0282994c49907894c9e11490a4a64b420498353238c721cb2990c00901314c7e07992fca63b004400c8074802f003c00b8074a16f42dc08a531b81ea0452170c2e105a61a3298cc3e1087a11a298bc06900da138a98ac06900d60b4418e53138076064c8805311800a026285bd0b701e94c3e21483b8a61b1b2436383d685ab045c16a82e30d19021604280870be14c2e22181a3015549561fc9254a5cb08749725309887e02aa983c1a724714c160a691f8a60700c406e8074a60318e439752f7889e101422692750c7a4bda225c609125d09ee224844b0be109ce139827b0be14bfe24a812284b703a4163810a84a7094c2e3825aa4bb0fe492e45578aae0bc26cac13501de064c8518120821b04346ca84c4a5fb054c08a508d80da42323a1c0d10e8537e60e090bd021920f641e8df902fa380a6b2cd65031205f46904ddd8a4a3772920c0c52481351e4e58d439a86361c6d482c91a8d33462c58cd081371054067809aa5f704cc073812099a714fc2a08c5718aa32362c58c52991315046448cd3075a3234645c587191532262c9858919120eb466a4b838a7e15045bf8b830b162e0297cc0d725ef020405b4d659aca05ec69452f580360452979c079012d491e29f8545248d4bc60a984e29a9304541754b8b87ee0ef20a3c14701e204525c4cb8b1711350e9788d490586350a978c2c5058e3622915c5410a7e08bc91585ba86470e5c1914d1b83a2346a977d2ef030e05f469f52ef9a9205e46b252eb82a2495a87dd0fb1a5206146a450fb830e43ea973c01700b20282971c2df0dc5)) (q (ReplayFast.packedGroup 6 0xab4336924908e22d528c9c9e323262d4aa59c3d1096d52c628a8c2ca95f08dc31292c4a9231adc86751938d2a0ab4a48473b846e1ceca4f50cf855a0de42e08709219e464a0c6c18d0f711cee39d8256a95b060c71652638a76498c3d8542b897214ca29ec539075a50aa157c53d055e1d12a28c69528a152ae1ae948d84660a3c12b541ba92a314461e8a6b0a1a1444a468c2ea823057ca04447b90261a5429c847aa32717048c945c988e21722867c85d0b9a422c86747938b1607dc3c94957a822506c4ab54438d2a510a23dc47b108552a61a7909690d721ac8d2549186124a860848353059946d6317938a866b0ab437d81672922506c19a4db19b620cb22e4d1b50b8617249508706902f1a541d68816a94f0d4492454a58d5e4af2a09c6952825528e2fb8706a94308ac85a52a585660bbc07992a4a39f14e48e791a4a8870c241548361241d484e9098862a57f0e0c95f52bd897a1a54a21518da1064ce48c65147897a451a924c30906f20ab435886fd10e2492495e549f86ae4ed2a4ec2372589526e010816ca87b14eca4d481ba87a206a179c2f30dad526e2c59460a34f469c42752a38c3237e24abc165066b255c19a447b8d2a164c23d48178b26205c951549986ca42e42ef865aa2d31a548b4549783ee15b2a4acc3d2927144c53551b58dee2104421886f10c646d2a48c377055a059ca08548f811e05d2a46d141181d502e1ab82370bf6502aa30c69508de5182a45c5410b6a37aaa28c46f28a14cf6041933ca8871d143f3884d28851e7e0f091f10f3e0b3aa44c38721a9287e155823703c20ccc50f82cea7971bd43c78d8f04ae16149e54ee783c20d74773507786fa189c11d9076865f05741bf832f21a91d1e37c853b0c3e1d1a415c62907fe20aa204c3590812481aa20c403288148fe3049082a36b48fc3835195a3ea465496450eb8c3e43aa401c8030e6a46d49f0548786b61c2a8f2d08b23c9521681790330da64042a41d4010cad5206a37879710bd51fe30587168813444c20442d785ae1a32a3ecf1920c61204826466d8df219b295fc62721a94a86950885c90e31ed4438466da49219b4421911b10e321c495f52498ba24922554caa9195f51f428d8513195d51f66798511197951ee75581a31f452aa655b8aa90a1e2a1240ac631102951e6817902709023c1aa3bc3f709c551d61fa84aea8e712c4257847507a951c610f829aa84f14ec2019426a7174e2c89e546f8d9a1caa932c06d24c951b67da8f19030a3972a35ceab036a3d2aa34c5a10ca9519e2028432a2bb457409154658316384a3b7d3af07f61dba8b7c38922dd4aa635b92a8a8c718cc2be54618d6a48f442c545f87ee0efaa2ec6ab28b7183c2b25459806e00d42b254578d9a12b28a3c695075a451ca1254558b0a47d26d5c2a91b55504e2379412929f05e44a754538d5e41fa8f3c53b23cd41fe304865520fe157aa28c4bd28872164a218484a89f18c41c951d190ba1ce4a04847110c61fac43287d723a24802a25d08b289551361f787faa817502c199544b8ba219a4196544982ce057450a54478d4e4f42a22c63d08a5510e2c283a521055106314882ea87f10f42b5447b8daa11ec951543d82f2121aa1dc045008e160a3c3c1f90f0e1d92428c6b710a14af635b82a9257950e635791aca86f32ac234456d8c2e162c359856c8b971194065864b0b96106a3a4c079019605ec3a4543581d2042a4a7c0e90276253aa19c02b005e1222a18c6110ac150be30d864881eb03d408c538588b24e12320c3ad0d3e14e420085f90dea1f5c4178d8f0c821062a16c6010a951f663ec9200a85712143f78798a85314ec310882ea84f188441543b5804a0ed49e848598d2a21629f6c69527d950961d692a2a8470ef4218542182ca5022a0fc7e12631216635a8858a83b49840ba476f80de16fa0c7d4090ede063a9d8d3b12811506e3da85cf89ca173c421541788e20594a0b541982ca2acaa0bd411281147460bf8488a18f431c40e826d0c9207d48e854158c661b2c2bf5413897a121a6edc6391bb5504637e88051016210c88d85d106694af634a92bca81f0fdc1dc4177803e05daa06c39d07f20ee20bbc02302ed502e334882e9f4342448534257812a181c12b4f0580de01a414d4e499e0a39240c28fa09e5708ac14d4e899d1206d47954f9383163e82743c19f034639c2737ce6f1e5206d47434e6f833e068c7374e6185f63e4a705ce0b03163b140da8e609c1737bc0da8e0a8b5b07dc2d6442ba14e01ac8e04423884610ac2f8540988e25012a03d203202d501620084e48143021405054038e8a2062a00c0df01494ffe2eb85e5085d4ff63099104a5631a7c2fa859308e20eb4200854b256213929fdc61d0c914fe62d193f78d8e15fa9edd3d127b60ee2870c01f21c14fd602a87e508d14fce2af856307e20e6430883b8a7e301b49f7c071038d4fb635a84bd0db14fae2c281df0abd4fa60a98116a0c312f483053d3844a4f4a9f3c283050218f48ab53e58b6e405e07081c69b5b08b41524dab9b5a36ac3a24f439e86126480b4d0b8b16342a9f1d26102dd4f8623884e4a7bf331c25b42b985724f041a653dd87724b8697085bd21054f6e9e8807307f207ac2af45ad8d66185c2c5856d0b5a1b5a9ecc01f08f14f5e37d847110814f5619282eca7a7) (ReplayFast.packedGroup 6 0x2d6634e9380959f01ac2df4aab8802106a40fc60123e2078440f4a9f8b1234321a9c35306ae2b3a505c66f0bca1c9a4e7c35715ed214653d8aab213228e240dc5d710bd1fc633790f68f6b0c245b0433588e20cd2385c6cb28c5189621a843124ea101c9a290f88ba3201440588432236174419945c18e4e1e5c395453da4be4fca247c5c1091e11bc2388c2c891f170434a86b70da20ab4247853d0e16506c15084c10c4a377c34a86fd1086218ca4389ca8e1714f4247907f0d2a1adc15686fd0e16218c42e87eb1086474c84585d10b8637943da84bd0c4a377c296919d1afe206c4e7470ba90e1c2c1aa89ca8a7b1adc156848f0b821b443f8941b054213046ef853c8fe3123c2e086950d6e0ab4290853d0ba214ec2e1870710c621743f587f31026422ca198de50f6a12f48df93ed10b2377c242830d061614b41f48d7f1baa206c9b747b58d2a123c83f85c10f6a0d6c428911506e6447454f47b5a33a282a29ec6950dfa473c4218863290e1c1c2f989e3294a27a2247c48f20fe170436882ad0a7a506c15084c11bbd14f629d85d10a7237948ce89eb18c2314c273909718822ffc1a781652761123e34a86b7055a1bf442188410f6a213c92686d90612464c247853d16be48bc5ac453d891e464c15686950dfa1adc3a287e720fe210c3da924d090a0e94420884f0daa16143c6853d0fe218b487c92490d5a182c8b08aed0ca627a45fe823706ae0a3412b453d891e464c15686950dfa1adc3a287e720fe210c3da924d090a0e94420884f0daa1614a1e853d0d5a45848ce8c528fe3319c62a86ad23bd14f63f88c60891f41fc37e82ad0d2a1adc42187b5249a210442786d50db20c24247853d0b0a464ca0d92c7257a4afa29ec6950a7a16146b68b5b169a4f5e31690f89adb162434a853d0b0a35b431690f9233a2ffa6b6cc671ada4ed63569186a58f140453a52bf89ea310a8c9c2ad0d2a1bf435b87450fce41fc42187b50f36493424283a51082213c36a85850b8230e48c986ad22c230c42478c35257b18b494cc60b0ca149362e084bd13c62b9c1ab90f114cd172e06885caa493316430494a4a47b162c2c48b808fe341fc36586950d6e0ab437e884128c21fc42c294630782127408f8a74a45f1aac8efc60f2579206e1ad881aa37f00fc01d849ca23f183ca2c4c7180ca00d40198063064a0b9a4abc09516011e4e2d085608b8341fc95b85c11886170483f8793229a2cba3c9c3750d6e0ab48ce8c410f2631c22e0d07f256e41fc23886cd0d2a1adc15686fd229a467439583730b8227b44e4895713d543c61568377237d433e30b8646a0ff07ec62481fb0d6e0ab44f985c106ee29da83bd1a50fc64f0a4d0c14d134135b634a853d0b263002682cb5b163a0a3c56549578b16498a312c6b706120d5491786d8866b0ddc19a45c9855a35b2247c539247a19b2245cc5b0b2631a2197c0e724990b3611d832c83f7122c1978695059a07ec1bc86b7055a1724305871d0e321ab424794a718e1172619785c906f21adc2aa82ad188617044f645a78d9e52ca245c2cd0b4e182c4ab85c9065e506c27f84c109f20de487681fb188230b484b871910a630fc3568bf909162d522d3d41b09f20de42e4855518850cbe16683790d6e172486a8615257e43b42aa8625065e24246118c251656307430583010a1624bc14c82971836169c88f90f093bb312c27c8c42865f0cbc60f462586f21adc2e490d50c4a30224abc5c906f21adc86a8625181a13e460745c990de41d42e4869512ad172616682ad0d6e0de4437907503f62774638949f13ca4f5c84b85c898e326fc2e08ae893bb21bc83a895793c2527c57245c98a7227a2166c957059a0d6c34883790d6e0ab44f085c913c9255e1bc86b7055a27c461485c1188d0eee1cc83ba90e3118c2fc864a8ffb18aca3447a78c5e477a38dc1391a09153e356871a89170eb42ff86930d6e0c2492486d910aa213c37a87e90a9e0b24245473b8d2e4a622e0c1650b8119b634992c68b9f11742318c708b831bf434a847112ad123e4e58b4d282e2d52181c631050907ee0fd85cf069e30a4166c6b70d22433a0fdc303069e08dc962861903f6173c61241fb860607ec349868f0d6e173c16643018c163862166c34f276a1edc3c78237258a187c30a82ad06f217046108c230b4241fa0fdc2cd03f6173c19742cd8b9e0b34572834f0b9e08dc962861918490b361a785cf0c160c0c11b92c50c2a0c04356832f183e461c5fa82cd13c10cbe27c8c1c8607173c57243018b9e2d42166c73b051a195a0fdc34f0d6e0de4156866d10e2204c3d3879d20ee173c1849299059a0b2c36c83030602083c073813307de123c0e884c5021a1ff43fa87890ebe07ec091861f065d1ee60b294048b9f173c1a7869529221adc15683790cda11c462345cf8b9e1a541a783790d6e0ab4336847118861864a4e8ae88b9f0d3ca5a86ad295e1a541bc86b7055a173ca0d84c10cda21c4238846f10262ba461686d5046e161496291f50c3e31022e7c60b055a24bc8c38e190b0a0a342e789e5137e27742388237276a100430387470f6e27ac37a85a11b1e27a22e7c379055a173c574941715c1173e15686fd276a1cec3da87b917f2202423881650b9d52be34a834f06f21adc156866d08e23034a578ae8a96b1a541a783790d6e)))) (q (q (ReplayFast.packedGroup 6 0x3192584cc590d5230545848d1b8cde239262cc6a914e61aa42888c4498231aa43568c6a961b436c9c24b098d5231b257ecd6d0ff21c2257dc86523492846a1f8646931303a409d90bc92634f3c278456b8d521abc62b856b0d5e30822b5c93110c6204c4c486b10ad61abc61f850f0a163044618868f0cea4652498c6af12621a3c2b5898915f62c349048a1095f7363c287850b0e0e475c57e8b0910a62bea629c5f7253926264c4919d0ad526263578988955718d496647e3a196363a397c64f0be115ae397856b12621abc356868f0fc6448438347e390ba072c3918ba08ad715ac3578c5a8ad71cbc49886af0d1e19d462986b30c462aac316863918aa30442c59373186215aca2b84b9126915ae2fb83c10fc615aa555c66f0e4d1cbe357872f1665259e30688148e5f259c55586af131219bc31d872e92cf1abc55589670712316a4b3c96717a12aae3578c3f0a261abc536498981ea2f024b3c48f174124d635985f70b164b422b6c5f70ada1f8e3f1870692631abc3568c5890c301c403788578b721bc220ec5ab0cb10926124841c90ab1134427c3f307ad21063048988849f093c72e481f82e23e323f4c2a90d4621023dac45308164d0a3d0c22d12cd1e1634a85f7234e2162104c2091a351c7e3b1878524ed1b5e06d9387273e02f22e1c12d02521b2494945378d4a1c5a23dd0031dfe12047fb4321803e00749ed42359ada0eb43ec40f581ea08d463783210a9e0c844f980f50da20c7c3da8b610f424032190c0f5185627cc11a8c6f237e2f6c35b8321020a04245b082b30d5a0bbc17581df060a425c62d847b1bca1b5a23dc8190dea215438f43219856312423880f50d2a08d463791bf17b61adc2e187a7064211ec29b432198563124238869506421c7c42787e90a6d0c8634a87e7109a122419083a5180e0eb462d906f22b51e9e4f98b610f430d7457b45c39856312423886fb01ea1a5411a8c6f237e2f6c35b86d10b861f9c3f7885708f61c7c18f8b611b4e4aa238fc739189230ac1908c072812056c90843218d5a1a5438f832118a111ee07a823518de46fc5ed83050f6a0acc35682e903be11ec36bcc070b9b184c32d447b8fda1bd46158de508f5170e615847101ea1a5411a8c6f0a6f121c24484c118a2139c60383ad08f7425c62d40f598561a544f9823518de46fc5ed87030d6e1b441a78365063e1ed45b082a90212483c3cd87a10fde312437d84710e8a504c23d853b0a6e351461d871318c61b3c07a459b83ee318a2afc35d103d08861f1822088f71adc368831f0f6a36ac5b04235846a27ca186cc6323ea30ea11cc62f21f108d657b924d046a31a42fb869106c61c2443188130fd608e4186861118561e74a218b610d5e514461d853f10ca445c8df8bdb0e06101423d8b3b091708f48d9447b8d221874a4b828f18c65154922430d846a31a42fb869106c61c244318c2b1026219488b86f504721bdc35b8c5b091611ec36b885905ea30ec86f8c631892214c9244239846a31a42fb8691180e450c43287d7047231442318af7012a2aac6244239846a31a43488c072286218c3ce91bf17b61adc615944316c20acc57b8c070d22450c43286f51856509462d86af10c6204c3f5878f0fae17dc382836304721b5425c825389e214ba11cd0d9183202542c2858b18c647d461d93ed28260c1408282ed03be094c83986450ba6106a11ac6910b8644244308c070c0608d46318af706c61c2443288630dea1f5c3c7881304720c3462d8d6d18550c3604a86090d5e16841864239812a161411c8c5b0c121abc186d0830abe0e940ef908e8473161404a85210c7e24d449885990b3608e42a4841d083e174c1ff8257183203548fa84c9187630ac18693ec84731cdc615423595ee21846038603221214848df8bdb0b861a4449b8933126a24c435b83630e12219437a87d70f1e445c9028c190c5e3e4c59d823524da316a11ac23d012a18fc381853f0c121abc40a83fd083a106c1d283e724f6420c0ef81e70b0a094c83987a701aa173411c823501ca11ac2b587e1072e1cc2936d169185548169178c4890c31a4436891bf17b621842e14f9384664f0c3d88c5b0b0a514a430caf706c61814430862f0c6218ac60c8b3b18c608cc3848c491f262172430c60d0e0643e432b8861240a1014926cc4924933064917c51114ed4816306865721f208b415988150ce615142a0853f03da16ec03883f924b610cc17690b1a5ea44ea430c22d0b0a2bdc1b186050c1a1bdc59d829b0e12219437a911710c21ec42f78c6325ba16841d2942d18b521862c2860d222e1ec46318541216216842f88c1918b60ff443051f1a7921fe48d2510995ee4424603869123ae47c460c8c5109ee31228f8c8631026183462886b70c5e19442c2906b185544266288705239a21943eb8af7221230643178af7012a10442778e5d23bf028c948808708a5170e5b087b50d221adc62482a918560d8437b920f08e21e6c3ce874510c6170c8c151bf83f6123c61551938c1a195a8b0c401105d445629f948a9f271beca1348158e0620521dac1851f250ae630883b48483090415c50eb81924e623fec6090ff941fe29f94389bcb1a7c9024ddf8d7243aa6c7c69b228535fe30694669adb1a7c6c74d0d8c0247c2630c04124fd2ffe1fd926c97fb429403a8041089d) (q (ReplayFast.packedGroup 6 0x166e2cd8baa992317842ec82990cad31de5ed837517552f765d78c771922123c5ee51e781be475e00b809e915f22b4457900c9b670fec6b9456f8ade34fe0c2817b1a7d35ce1168aee9adf17842ec86569a9734a46d984151b6d2bf62fe8afc91b323646a54d639a4635cc1268d6e9ac335846b1824d1a4115be2b78d40a3670194030829a887308a45d383fb087146c60f08af6a34f36346d0824d1a5936be6c68daf058e352a8cdc53f0a824666036806b0b7130162a085431809342e2a08d0a9a2b14fc2a08c5b0b0e318a687cb3b051e2bda685cd0b0b26161c68a4d0b8a7e15046858d0ea32b19146d0518f8a7e15149dd51738a5a07228acc6ed07f643ba890c3fb0b71444e4f98c2b02122d82884c4cd23f5289e5138a2d0b1628aa87cc0cb027606140df50db89da432a795c0e11e554356597828f15d1432e7da852720b914a67da90630a52417284ec5d72735423e1fc9370a0ef484c384500d8b6216cc03a4dab9f6a06140bd8f1924ae3e326a6cad9012a275a68dcebd088a415249ac691126933de9d984e2999318bc0238041080a114263dce591f1205fc7884c418d4a45625ddc3f308992e9e01a932697470fcc02684a500460f4a485c043008e12da484c909121601d25cac44324a10cc6023935e831b0d5c04a818d06ae0cc2136c62304d92d1e30283630e112d0e202944496731bf4384886510ba512c8064aef8a8214fc2dd4aad9b56217252ccd8f0ff2379252ac37925ad292e2fb870884db0dd42e481f71a9a09b236ac22903d91abe042913a8d5b082417782eb044e4702354d0e705390b3e3518109059d1a3e04180268cdb082401a803305d916666518cf68aff082403280350066018c9ea456b94a6123c524454d9496123c52a453d94b2123c52642f384120ba417182ee85271b2c319870b0a7a15fa104c66f0ad60bcc35482091a361ad425e82930a9a469443188130cda143487b8a708a9b0a4c10486ad0a1a29d2149c5990ace15ac3548d1b041212f45d390ed0526153460685fd0d6a1a3c8d3868f0daa19b42c28239188516663568c41188e15ac2fe868f0d52082435a8d1b097a1624968454d8412145c2b586a91a36082425e868f19920bcc337919b1559130e27e8c0c893b2f4c2478ba28527127463d424591ca298a104c5990d1e15ac3548d1b0bfa469443286f507560bcc2a692b7048a0afc3378727233a185452d93c916721abc922829315de00b42b689350986082259ccba520ee317252dc5930b1231722ccc6ad05e615348a08c47182e144453a454d8cde0bcc87b90cb048a1aa42b5868f186a1abc573454b8a962e92122c2f30cde43dc1228d1b05e61aa4337854d168e2eec873848f17cd153659a82f30cde439ca40454b891e2f5222fca5b091e293a17ac1bd13c9091668d82f30d521ab41228b39052a4ef461c429597b2123c5d44245848a1aa468d82f30cde2e74597848f21ce2f3a122c68f0ad617d43548593234a219437a854d103a1bdc29c82bf05ea186c20192450c8e20bc122821108be0a545ca42f585e619bc3548d1b11ca15ac8d2886308e21a3c39388130dee18ec5a18b2123ce15b417a9172841300f410443ab875616642a54d1b983a29942888c091a360bca839d1131a49332635a83c30c42436a602c3f507a92e56108824503a6078a435d09d1ad9216606d827728e10bce17986a9104f03d45d547f3a2ae3b0237cc48f17291276356849d18091abe2c9861d051e491224ec2f3180e2fd4354856b0df22fdc5308b95023e11bc35a84bd234a219443186f50fe6204c357849d0b0a0f0438546f98c66217a357cd6d10b22fda2c1c37d211d0bce354856b0d5a0bcc28985830d5e21ac623458385e6144c3568583188d1abe1798513165d160e35482f30a262c2462c85072836146c28c86b10d5e1be430f8c2d181a160c62046f9a1aa21bc39a8d8f17f11abe179851b0a26303435482f30a0e506c28c85130ad61abc31e8405089a0f046218593185a2e742c18385104e3102179ca690d5215ac35682f30c4e29241c1907314e90bce52486a918b213e4a0d850b0a1e11c435886f90ad61ab43478a75147e298c53391a50b06473c431885d14de204c0e5858905e521ae358886b199143b61d68d8f231e46c286dc589258143662788530a1971ab461c50bd812a08d2179c6b105e643b284ec7f91b1d423e1c18b90a0e71ac443590d49b57072c3914cc98c4e522262ccc1d0a2629922c1c63d0cea19bc96483d123ea132c267858318b2088c98e80b3089d2a566648a950a162a4a664c5130a323322608c62f08991abe35793ce89831304a0d4ba78d5a311a584c38517392bee25d92228d531aa46d58c6d15f62e9c58486af0d524f3c60a4ba78a1e2e9a57dc6a9184e15ac6088afb0d52300c35486f50ad637941d687d7182217f4584868f15e6092483989ee8493174c124507386c64f2a837c3ad0bfa48048e887090306062ca04909d1b4d11262f784490515403611d94409f27469443187eb10ca1f5c23883ad271a148c2424dab8fe22c226d3c471075a12226a2c6750cde12da3ecc3ad0fb2379262cc6750cde4f7c2564ba78d523112560d36723324c62232c5871581107e232841f019a192a586c5f5075a2c346c74b098d522e9c3548b0918b20e145394c599612304434786a92546) (ReplayFast.packedGroup 6 0x46c601a8037286146a6231905c8f2718243c951958ff222923c9c035006e1e4a6fcc0f5116932d61548cb491ab18641c28df8911b223408488d4a2fb222408488ca8ff30eb43fc40578c1a015a07ac79501e9457e01a80370c22159246bc8d70212223a889c60b0a6d41c688988a48ff341e43fc9070a20f181c883515980c60194192511f8c121582889c1e100c60184019803500ca019c484888702123bb2887cdb912352346468859311ad437e18482a9059542ee01d915e930f07848f8497b8b16261a4bcc97b0b2625e265ac53919691c362fb870c9dbf06ac7354ed39ebe485479640f581ea45444994a1f86ba059450f4e03806600c401a8e07049a3baa6f0c3ad012a38e26e8ce031dbe05ec76940f5924e03d447688f3091e23826e7c6b30b1641aa476c06300c20194033890881eb43f407a48a98bfa181445440f591da03d44cf438d8c0a0e326e5c69f125137161ea84b69b8717dc8794db98d56447a6d8d36b087e50da6d6c39700aa1f4492c83c487770fc41dd4d9d9676366e1bf8b229b2723948ce83d89b2303249b04d8b991e082498d4a29832604d4514497592ea06fa6c3c6ff0e060daa6c2c6c124c535f62228443208135ce29681ce862300c42a28543062135a69a9883a8f0f0e5c1e241218f0e04826b1c3e121fd355e1f290fe92a7036c4a94b8982f64cca5c3cd6902fa36e25c1c3eb08d2448c262432d8a822e0c5c4832d0b262e1a6aac0ef0e3512466e593b70cf617842f486870a7e12ac256844d1ba2375c6f0843d09212e262a08b89170535460f28c4c9a87178429f85d90a8216d46b98656865f04cc19748819a86220268ac43b0a062aa2687cd1512d5335e2f085e908a512262378488994303749834c9181ba055c0e34a9f8bfa1a646cd4a239bd646546eb44918922302a3d5cca10af51a3e347849109263552347cdcf0932355a005c04301f2002a332c66508690eae9278096862f19ec3438043008e12ca188c04123b1079629f85411445044626284c1098d03b617b8b1e801715142a180310d1d00063bd87ab0ef21e043ab813d0056084c163811102160c5c1888001001603b407586b70d2a19c40f181e50e8a180440c83aa949717fc957495384f245fa49bc0dd214d20d606c90a68f4f055480b466d86f22c8a1c0cc3f03c22ba2196c58919ad07d60fa8373065a19b45d585eb0d1229dc1bb8bdb06e20d1a196cbab03ea0cb41c08a76865b2cec0fa83730bc217ac2a0832d2142463c141479f8c9220d4525432d92a61a2433982ed05d219b40fa83730bc217ac19680450f3e0a1c6c8834d06d90cb64a986890ce60bb4174866d03ea0dcc2f085eb05060a2c020832c8cdb2eac0fa837312a619ec2f085eb0d1214fc2a28673153e2f6c1ba87a70cda24dc57e8b3b0dd6343c36a828305160bb46be80db0b351e9e2a2853f03e21e9c0fa4a9f8a8a14fc0fa8373293207c43d3c6731756254c33d8afd1aa21bac2c28d871b160bdc6878d848b3719ec33986eb0dda054c806432d9b2220fc1b641f597562bf42cd8b3b065a07d43d38937153e1764648867b0ce6254c37586ed231e1a248d4815305da0dc26b0c5e90bb24b74219801722752a7e4a9853f0a82347c2da8a9e9a3f19ec29f85410ce64564375479f8a82151410f8200865b0cb468f8d63071e1e7a68fc32d1ac61e7c4a98d930f4e0cec5b08a7713e62bdc6b78d9d0bc217ac344853f0a8a19cc68786d5233615e414282ed038e4a440a38d1f1ac1358e2c28d9c9a3f358c0c9817b1a3d36a606c93069b3b254c33d85e10bb219cc3758653153d36660af8c489b270afc0fa83710f4d364601985450a86022407980269b130cec1b54c63a89250644dd479f8bc217ac1418d0f1b850e3611b8db0865b166c59d41f58f4e1e7c1b28d8903ea0e34685829d1b3907d657e8d890f4e1e7c1b2834f12a619ec29f854118c6316c57b8bdb18d21b0411b82ad065a1edc88b90df03ea36446be910a9b2317842f5838f050536263d3879f06ca254c33d86890a7e15143398afd0dd645f437685b30daa0bb40a992fd263a32441c68dc49afb466c6d64d7982ae14b48604d718bb219cc38b479f8a7e1e9c1a789530cf62d841548c5b15fa2bdc350860122161614889879e9a1f15042a2822304011e9e3d389530a7e151468781f11b1235465b091b118b5343e3448da90a8219cc17482eb2142343a4e7c6890a7e151433993bb05d11e9e4e787a69a270d844f949cf92a61a2429f85450ce60ba436a89530d1219cc17589f30cf62bf44a986730dde054c2f58689139e2f6c92b834a9a1f051c687459b8a82151412e82050b360e4c6c94d0f9aa20bec6c84a9f953e37aa685cd0f18d115a62b48d78953f342c29f854118ca2a7c68945699ae215a46be4d159b3237aa4a9cd1512a617842ec86509b3336642b48dd09a2b42ec68a8c68a177254c6f547c585ba1f126c6cdeb1b9615246c650b5a17631ba57ec82718d9254e4a986730bb21c646de8c6f13e60d8c57b49998d3e2bf24a9c9530eba466c1178579220648ac18e82dd0dce48224bbc43309e1254e91586e7216a19ec2f085e90d0e15040218041008e266422884b312a6443c4bb50b58a82151411782011b32481485a853f24561b9c2a193452413236461550b59ade48ac2d8822f216a0a6459d52058a82))) (q (q (ReplayFast.packedGroup 6 0x54104879500c6018403280670c7e18741478649210e16144c8898b282a09a212fc77f20ea1cd42e487090d2223aa05dc015001e082401a80371236158c30485a304da248a02bc77f002a00d401b85f324f622a2008c035006e005410485630b0a49ec304877f0cbe1a441668c650f6e168c88b88e90f622652007c795126602ec03180110252005403081c7001e03d405b82b30afe019400981fd006222d4452888711c2225c14789230f66015c48f809503ee37c4710819b1c1902ee00a82b30afe03d48d9806300c2003c05b81c7129622d444388971206029c7428033006237cc0c28e62802b005407a801300ca0b0c41480bb04be1614130899b128646c44c78587086e265a130c0bb1202229407a88b51192097c2c291b108fe4c8448d425f8586248c6fc88c9002a1874496869d0bee22941af828f0f3d02ee19389031bf211fc3bf85f911921bdc34e870708b217e431483ff00c20c9c414800f01ea02ec009806510ca21743ed881d0c96191c2c28261088e34dc1e0882b0e16097c0ff8e9284c311642fc80f5002601941308265105607f46cb4255851e0952193c795126603d445a847f241e0c9a23fc2c312450c9e161892312961dfc46480f5124e22d42fb869d01ea004c032861d03fa238418486b70b5a20e448f858528290b0e4648795058624ca164c47309c90b0e03280630abe0c9c07a80610026019c3bf86f70d3a22d449382c90b0a0b0c48d8793121207fc48f88e10d6600cc01b82a90612498c0fb8fd508fe3bc2161c9270592161416188e11a4a45ec39d42c99112246c44580f5002601941648653123d0b2607a88b5002601942b381ff0591222e07a88b50026019436581ff123e0b2647083090591222601a8037223d1dfe00a892c8ca707f43bf455f802a24b401b87411236015c031806100ca019c8ca890880af005402b8900859307dc4714015802a03d403080650592481414f88b5114a248c147855e85933f1400a8033006a0b2417388c885930054031806518e20c9a161c2c30591157e00a8031006a0f0e7f68e3f04a23f0200ac829233a00544148db900ca019c1e185ba802b03d48d988290ca6248c00a88290abe0d941a7826d81ea22d4452828f04d921ee0c281791c29157e07a801300ca10de0fe941484db03d445a891f11e6238411dc23b04d909a6468897a802b00546dc8269124e246c48f88871192238445286970b120aa4184855e87874ecc2dc426f8d42478a00ac8290d8a1a940328063063a1bb47dd80151b72019c1348cf70b7109a68ce8828802b09a49c1910f04de182c21b9215078624bc96980148787443c13493830f2a10dc4a285ff04de260444983c300c601842c28235012a22ba00ac79501ea01840078015006e019c05d895107aa12f66be8eb1087a3aba21bc269276609ba1e1c26904de1e549d9896084df443c13493831b721e5400a806500ce09bc4b0893912b61b14472919d128e25641ea85b908b2161c884905307862552137d10f04d24e0c3ca80f500c2019413788c5128a267444988ad053e0a3c21b426f84d236e4008801500ca019c362919d0b72442423c86c522161a9437f87270bae178438c868d05a23ef2134d10f1b7203d40318061006601940338269118621ec13785bf097a22dc27393b5117222c414f889f0212380c77e44bd81ea09bc46088bd1172164c2fa8033006e4ac411a83ad02fe3c32137c0f50f2a231445e869304de4adc45b88b9117643dc23884bd0d9624a42c488be84d336e43ca806500ce09a44cf897d1112182c95b896f21ee1b2c2dd892f0a122532444c269112231944ae806500ce36e42df80f500c200d401b829f11560a3c21b894109ce40147f985491f7d10de01880371bc109a64768795126609a49da8437075a240221bc06104d203d40328437053e019c6dc85bf276a018c01b888b09be22244bc88cb12c5222e07a8061001e004c01b8065228202ec8ce81ff11a23f847fa82651d65222623888a7111e22248a3888a914f019c03184df119e12f44b6893b114e17d42c990bc919f01940338db90b7e00dc825919d11a110de10480f500c60044007803700ce18fc95b91eb28fe221c488890d2366137c4798175242612f40b28f8484d336e40328067086e09a4305862d21ee1b2c446c5bb0ca109a61d685ff01ea01840198031001e004c01b806500ce16fc4679141017646740ff88d11ada3c346e48e531d66411c7f0881911ae2234209826926f123462c985891329233e03280670b7e0eb40318033006e137c467859311ae3c2c4b648cf875a2522465c4bd209510de6dc806300ca019c91185bf086e137c49f88d11196233c2739060886f1b3439389010bca175c018803709ce10da49fc06500ce36e491185bf006624fc4b6888b1276164c08484e71e2d24fe033806309be01946dc92230b7e00c401b84bd127e184c8c384e7141610da49fc033127e45f42c98f12a44709bc4804f0b897a3c2a2eac6fb0ba9484e2738db900ca019c90a919d0b76484c329c60b0c5a194a90ac795128a0eb44b0521392b60eb449f426f89ce09ba8bed17d1271483e14788a4a41305fc7b75087806a00dca2c85630be64f32838c209210d3f166dc907112350b0e019803505860b1477642c9806600d47e282c91e01481630591f18d4a1c628ecc2c71dfd) (ReplayFast.packedGroup 6 0x8ee147823a91ff036c03a479f9e023b9476c8e091de63b2c0bd874682eb49840ba44ff89fe33c2321c5592559106e04a85fb046e1004a108165100e202c3eb878f2236106c12b86430f3d23f6022822300e91e8e3d182ce91f70aa46c248f98d8e1bb2324c1410c9123de0af8a3a857b1a7c842940882eb0af40ba48f38d3e1a8c5c248f18a16143c4fe48ef88c6115c50148ed942e27dc22c8a008a9309442a48aec91d7124c46348e994622b740af89bc91cf3dbc7c488e38c8a3e3a2eac3570ba913fe27f85070a0213ec67344ff89fe2acc27a8aa689ff13fc27c8a9a91c306dc79246a18d921a823d5c5270a4a416a350d4750dd115ee2bd85070a0613fc541459999461662303c07300de136a2ccc7ab0b3233ca2eac2370c0e17521e0c1090d410dd61ba83c12369237e78c8c8f20c5235e9bb8a5485e70bcc104806f044e4c6c17548d180d20c72467c5871a19232e114822f05d923262fc8463219d231e09c84c7194a00da426c0cf268d19b6597884d0cda2cc2426c547118e2c9c59584710b2614e437d93b5163a213458f48c796662cac2c992b11ada08d441087ef110605fc4e4466d89f628fa2c1c5830cda2c7a38fcac915f2029c51a412198020a3c59340078a7e1a9c346400584161c7c3a880a9000a001c09040ad888602b2462c22505d121a635386ea8e0f1f9c3cd86a302121c1c9538486878b21a425583c49187175c39348c18bee2ce245ec6ff0c56182c2f845758aea4282451c28f27f5221637d91608e8f0bec3a347d9805200b4017802b1dd637f42148ee8831f052c487891509f622520a5c18f121e1f6444289070d3646440a548858c0a228a3ecc88506c6228a3e9c6c50dd9063e48e892b124a228c483818f2706248447f890f0bf600a4016802f0df61f64200920112321f543e990970fd64de40a582371181063e9c18029005648141a7890711fe22144878607031e22f40b288c18d4623c41b288c6917f181c90048bd805200bc900918902950cd636083348b3715647c8444b8b56112a0a5c4712865015e0a58056801f003c2cd48bb801e4032198c00f066122e60078bfc916f003c87a42b5801e0ad245ac00f2261090e00782429167003c89743a3801e0e8a458c00f11dd22be0078cb09067003c41942bb801e0aea456c00f21b922ae00790ac9153003c8524027801e009a03ac00f00e9229e71e8ffd082a3fca452c9c3138a14444d248a18c1207b244fce4b049a3f1a44bc62d289d103e048840e909b1cec36b884c912713342974891a27e06cc0d08f30911f1a7c837488b8d3e3e4a2e5c5f90b951e4e30e87928c5300fc31441cd82aa07323a3c0ef14511a863508a1e8b3314842cc42498b8e092219ac69b06691a6634c874691131a0c049448b8e06122a443c0391b210e1e1c38d9a91071a7c6d344498c7a112211ac5ff04691f662ff87d88adb1a442b647078d461c1a401c69b1005042e099810a8f0f0f7c3c34035881a00d200ac3f3002921a627393fc906308248de482b841246b2174c20905d10bbe10482ee85d7082417548298d3e4f2a3edc6fd19f91e7e37e940a8f2b08246a447938bf64ad23bfc6f716b1189630686248e8f1bdc8e747438d721d1a39fc8d3215d1cd63678aaa8e170824952470785564a8236bc6972551190637d86408cbf32242484653801e0fec1168cb08c974c2c2938a2104c1192610b87428217039c0854647873a4d122abc2090aad18a60698d628b9306d409980e7093209b485545ad8b5a29d22d4c5a91f4a06e474645ad94a60d6451945a9834a068c756457f86c60d7c4e8455f888e29dc23fc5051831111e283850314c50a7e14f836306c22b2a21bcaad2285050e0a181410db10f168a9844f275249d21e0c239080a18bc2a1854109224d0c1d28451252235fa1cfd1bf14e509ce13986d686eb003c11c913d045a18bc2028fb9089a4e2c06d83f5214a19cc343867b15de134c7ee84b0864f054c97883270d92136a193c15324cd0bb610482ec839b42440e643158b52378a166c43b1a2a2aa427b8ab285871264851429fa356272a136c7530f9a02ac00483c484d300a4067873e84c3068c0e0425f88220e541dc423f80da01ac2de4127801e19f4374937f045e465a07ac0cb171102ee1f383ed208902d601580291bf5024e0a98d8a80cf2924529848f14c9019610682fb062a4cbc09340639e0e061472540618296170c104831c80af20c491882090b850136016920a806f04e40914035847e02d40494033801e01d45f7822d0dd500c61cf9342802b1294026802307ad004e0bf825a80231a6c8b393e0801f003c00a80f5116a23cc019915900221e5407a8013006224cc45a88e1055a0dd401a83052232467448f4035802603d445a8015006723843bf8011006600d4173834f20e61722018c79512664ecc4914013801e23ca008c00f002a082407a80610062004c01a803700ca004445988f924f6457c2b1860903fa237c47b88a1053e23ec147805711fa168c4418bd3012a07dc7184057801e03d400888b3006e005447c88a1006a49ec30488fb051e187410485630b0a1dfc34892448023005401a8037002249ec48d4011914a015c3bf835901761dfc1ac8df901ea004c03281fd04be20dc031806706ea172488d88690e121a44008898a80cf239c30488e880c7)) (q (ReplayFast.packedGroup 6 0x3a0c70f80a91e49355606d80329a4b21f4692887b125639848994d49853a439c1b64d218c7e0dc41b6907f10560acc2a08d209a7f3bfc3228f1a8e8f3d4c7c48fe50e8e4072541ca831edd34ee7d88f1102f23e2269bca6108c629aa692c87b12663c9c8408f589a43288c46585b89a3b239c5a481791e2134567b58efb02f23e6a684ceff02f23dba5a4cfb71f3926e64dc8d091bfe062477b49b99f2e388c0c58eda88c31184555894926b126de5a58b511692123c5ae49af936e26c44d789ad26e626e2684c185030e38da0edc3f728be503c8cf93a1000e05dc83f81da99ff2af443d4cfda76e339a48bc9170389077685081dd05d92fbe01d8f5090f72fbc43d817b1bfd1afe4f889ef13be278c35f89ea99ef05e40c28e1c99cf17642f4842e997327944ef850913c532c64f3845d13bd30a619d836c852b0a546144ca58e024f8a456c6890d0e22b2651c2b505d5308e79781ab1ec5127624e8c22991b3aa48148f490b923c0a35fc6910d7d322617d800499070614476498f8076263a1f2c62907ca4d6263fc3f70735311e0a684de80e701cc6234c7180da01a426f4aad805e00a45564c5787f616f4623c06f09bd2ff6932920309bd2fee1fb839d26d125161f083ed1ff1250e22d8467150920f641e8943128a51947664bef90f63b3a5d6ce17030a3b425c4ca5306b629d22b7c56f1a4634fc68e81791a412dae11688fe944b27bc51289ca94bf29bc2c38a6c9437087c0ee45cfa4c20ceca4744598b9e32e42e7845918fd0ed650d83b51dc5286e7248189030e381a1dac3b51c5527d62c9858b19051ffe31f87fe90fb21f452f48ef8e02053494a48ed8c7e23b4477845d13e91ffe50d87fe96670fcc1ec4af382fe38a200bc0e3002d1a065b58af28cdb19b4599437f86fe1a025b5cad1237e2b624cfc99f15e52d965b2845916d52e1689a88a717592dfe5948ae3851e2b8a5acc63f247a164c5bf43e587d20f948204b3ba2b60fec58e4a298c1e4f420ceca2916b102ee0ce80bb1673414c1ef9046931f00fc4c74a5f94be3b1409b8edc964f2ce46468c568a93081c101894888c32e1459d40518a9206741f3845b08c22ae45568051164d2e1609a81411e6e19147a24aad955a38e2514c0d114512d6651480d5019a38a255eca3f051e28ca55cc199033e3c8a2cec44f07e62be2232c465157a162c55c40bb87c202ea0cec5950b3a16346844195833a0652232c59308c92cee09a81411e8122b608188ac9673164c67f4b3181a600ec09a936126ad00e601d8038964f3e1c3228f82963b16f42da822928b52be631c840b88a60f5e227840b07ad18a606981c10ef61df4338862901752aae01d8aaa942f111480a4a0181a228020caced3032a39f40d98f1c92f725ec500487d8276285a054c077033603dc0548779051e21f2556ce530c8a39422a4caad0a912b2600f83d6955b0f9c1f68ff4955700fc01e8f32807300f401c8e6c95373e7474d819b1e792a0e7ce81931e7922464488ead1f4a066c7a64a0381a6280a52fc13d027604cc79448ff808223fa2a4cfff07d23fc2132ceb51d563b0c2a48e90833b065413281a1033a39a2189c2fb0625295652a905f07ca415252ac3ed07c2416251ace9b24a238fa518ce9b26123fea514ca290196034c71d4a299c46033c7cd49a5934a3a140618e22943f3af40cd8f52942f050409a8ec69417010406b80749407031475e4a01a47648dc74b49fd94a60de453b49c5844a08ac17649a5819603146f940ed9dde3bd477c89a501d9270e539859314d91f6e36187da937b305c2888c46934b3bbc1358e628bb7176c2f6843482430484570499f851e2cda4cec0b301c5266e7c48fb103263d4a4cbc99715c2116457149978c7e0a3c090845916510fc602383f100e9265607781ab1a75264e230846717f5264609d81be931f00e473a498b818e03346f743ab87564cb24c0c0e702490a46148910092fb3d5c0cd8ec292f7031c7464979807e355a4b7caeb051e2cc24b6c5831675258e306910492c31a9c841495d87e612940a684e092b7055c99b49598dfe1484892495587ce264a4a8c5d90bd210ca4a6c43f26124a3c3c3405799ca015a4a4c949129a08641058fd6929b25247e7820f1fd12526106821b042e3f42054c1bf144202a23b4c49525fe1da41e54947843e07f241ec943031220f24a2c181030637ea4a1cdd31ba109967908f5f03363a020cac195035a065c0d48e6a832b3b4c0ca81931ce500161328004928305ec0bc8e088b9311142e4493f93ae26a40b389e492770d943cb4939927206bc76f49399cfa06d478e4065826e0192499cdf31cc605fc73f492d87c210f42e4492b9c6a3bd40bf8f68905b503434643c383924e0c36286a50dfe0f0c29690f7229e467437686e90bae17840aa90a70e3201b498a91990d1a467c41685649187417472e84152099227e221843d1d710f0e35286c511861c5a125c3c30496227a494d2091c7d249e0fd8a2a924b13ec4f249238c161c62490c4cd0a65247e35191fe85af082416b491d872e1efc3e1926f078d246e07783eb1aaa1304463491994ce245653b89118a1629a23a4c5591f590146065874901ea0144a1b490f82ae136a486cba506123192484c10903c23baa0eec1dd0401241e7c485271ec9240e6318a5e92033de47be84151c35) (ReplayFast.packedGroup 6 0x14c4452486d803e0ef20c9cf8d1eaa064c7da484b9e6206d4746483d8b3a09e414e40b98c7e05d405c882d80e631c415246bf907a1afa1f2cd9b229621b20e2c46520cd02ee55c8c228173471c0ba919d0c7e315c118882d114a02e40ba919d00e631c405d884f003e008c05b90fd05c205b44cd89a881774d2c5a48d910276365c01482e111ca19ec3378639264614840ce919d0e0211342ee8c7f1096420c13f80bb12922aac0e240b982ea467431f8c57233a2ccc118882d114a14840ce81751692365c6c882e1005204ec0398c7122ae02e405e899b003e452c13f940f269625241f248a582ea0a82434c531054120b68e3919d02ea18fc62b919d0b3a08c40ba872d85c225f44d74537951e2a3449a8a8888f303340679000846305d4118817502ae467431f81c7202e08fc6b143b5a33a315c70d82a080c7018c7d142e195362d2211dcf5d128237cc76c42318a5a470a0f4c72d0cfe47da0bac7010d8a453c2f385e102ea08240f485c110560acc1a592610462381c8ea42318d8a05d4104914f0bc21c040f482310b82179c159834b24c241c441583190dce175c11d91dd004a11e211dc6e707ee467ca2f82e1274108c60f4817523b620c48a8838a83b70b5c1ce81da83d318fc4a5914f0d8a17840ba823b23aa0fdc4ad9151233a0a741da84d727060db441582b3073a11e45c580210036081405f81e901c64c720f4c8cb063207a411843b58c7e454414e894b229e1b148ed85e102ea0824477823b23aa256c84680bd127630a43b5893284cb38440c28eca8477454431f829d23b646ec132836d069e0f0c8a8894b04762bcc4cb887a84cb05d48ed833b06ca099486c91c71296454490e852d19ee27246c588a5051e369a132c17506ca13cc13241758a6e05d20edcb8b24aa21a20bac3b5229e05d40ed894b12b64544646916d107908ee8ce9151137e275c4e489eb0476274a1dac1db229e05d44a591d5076a256c8a88cb9137220b455e4175a29e076c8ea817523b6252c8a883670d8a1c0419b80bf003e006c68a8b8a82eb0ed48a781db12b6280c0ba876a9317262c4d24a03876a05d450143b58d8a1c040a6812b004603f407d8c8282eb453c2f091db0d8a1c0419d836b0d4a05d40bb83b51715280e8a781db12b624cc9c1837092670fdc8ce894b1666454430389a909b6080c0ac893292b717942eb8a0312b610ca501c52d24e920b64168e0b1d11229e2008010905b3a1c0c48187034637b20edc1db0a6f18fc8a8829c849706240c38e0883b7476c416914f0bae092c37088a703b50ed6930800727b250720edc4f1229e175c29b81db105a476c4a58d89076a32e2453c71909df0cec1b3424b83b6252c5a48a9b1971076e0ed83fb121e14b4416914f12960f0c8ed93050bae467459991510dc21b9c9ba81570c7e071c6c490e101824664a0794470aca075c12588a709de0a7c5c29135140606d479d48a7918651ac44f829f18e5092e55e88a714c1076e4a58d97105a4dd41e1815723b6453c2eb91510d8a1c040e481c71b1214b403581db12c207cc125482d905a1a946e990d91ba2454431f8607211a0a8a6e8c82d0d4a1b846e890d91ba720b43708157202e374a222c4451d75374e6e98e1b8a5a358a702c1af1d790f9655583e4905b453c2eb8e05105a1c642784d1d833e3c92416c82d191b252c65c482da2a218fc14e882c975b2eb40bd81791c0120b66468e050a5a467426b84d5229e17842eb894b166645448ed8d1d0dce0d9c68e86c50e0218fc19b9295105a386c05e88fd0ed624ce55e89329c37038c8cc80bf003a511a702c94b197233de7c68f1902fe3972579caf31dae33dc7b04af395e633dc0bd8e0495e72bcc7704265a11a453c2eb894b04c932364a5908d229e175c27582658a6e424c132417586861c040ba44efa05232341ef902484cb13bc13249838456260a1adc35706b62bd270acf531fca0bec80e4e0d9d0e3e8a54dcd97030a36424becb4912fa2a6c322871e9907001c5c54b39a4a6037c6b140ed81da287e0c28e3e800b3e747468e0d1e6200147ca471f943e3ec2314cfb11cb2061478842659f6a397482e8c831e31092e461824b0e3e09921f2c62926b20f9459c4e0d9f3e3cc417d8f949c0f0e7423c4e038c8a41226fccdf91e3137f62188613230210d420383bc81eb1ddc3bc89a312fe48e407a8df69a7f05e40c38f7690f721ec84f4d2589da358a68ecb4911ce34740bc8d3e9a2b11e40034933833a34544998d2510f610fc7cc48ad8eba22b24c5c0d1131537e67da81791f191e7e3cf8df91c4d37ee0bf81811c9537e63cf81791be7061470f4df19eae3cf43228f529403191481f497b940225ea6f7d0011fca40747a98ebd018e04dc0024de385fe0bec8094de19e9a3cd417b8f46940739dc75182fb1d2505ae7d88db91f123d4c75e8a03026a03bc03e816b037d374e48783c307f637462748d629b9301740194db99d7a3e240d38f529b4f3a6479d81a71ed9366e13c886c9507037c01949ab935646a44da499b9692239c0c9899b150619147ab4d979c7e397c3228e5889c3017c02d84e09b233bfc78d86451e21362e4d689b30a1226c26bec20905ba1baa6b1d05d200e19148334939a00e19146f3929b20cd1dae49c81991d06066c792416b8ed605aa6abc63f0a8214fc8908a228153))))) (q (q (q (ReplayFast.packedGroup 6 0xb521d8c2190c8a415401f9100809b01345a440f78b2e0ec2026cdf1033e1b244ba8d91005637c409a803b091a20ec3b2875f01ee400480480d307da1ccc026820f04363f047e98feb05b64b924b0c527200103de6f8848d00521b244ba8d9110761d7c3bb8765005604d406880f71be200ec4bc905f09d610a42168961209e4d8410b821120423f3416d92d492f30864322897921fe41541f480f508524ce207bc1351b2e0b8407b49ab8eee1de43af897f2622048a4bacd7d191d256e5a4848d1366239c0bd8df111bf04d407789750245212e41d9129268d03fe07f8d5f036235da014cde70051064e46f884a805300a40c9814d12b523c607c921691db103421847f39f6a067c7aa41938052064c0a9895a832700a43f981c9262e41740c9925328da27fc47641939bf2064c4d547f380524c5c0e488f10c7e34941fd93af0ede37a47aa806f0c2216f43f989ff0c6a26923f9d05d03923ed465889b91bf2066c3f948f18c7e23c24d9cb490332239a223c6cd0e022682166c2cd1552111c5484261818a0982325c0d30c951a761f0869c831f1b440c749938c164b4a056c0c90159228e2fd88a29323143ca58498182664a2238fc0dd0e3d24e60998980917b150445e48898c5e454a33ec67d1111245e0a490c0916f1b2488448b58c3a431a20fc5f9083d1a760678db08a071a7483b41db9f1a06c481e40ff833206946b340d7940240e2014c9911bce1b240148de9012500a601480d70106076c929806b1aae4b9c0b98083167203fc9e088b52431076e0b98c41116e1b8469240d78052324406b8fb520ba3e340cc8d3681af00a464881db0a06181c25292f701ae113a281c029192237e486589b483b737e492581db0ed6140c380893920b9076e6fc81da916f1b2467e93e283b726b44d984f7136900a60ed901f0392401c10b8f19027a3974066802920ba3ed4865946d1326245a2edc44f10d2114c02388b688ff2aa4223847e850f0a1c4488a0283b7310421885db19fa1b242688d2106e21a2c0ed82ec94072af4452cfc1114a47647f549ffa28251b44fac9f3135227ae28989e49373298c53589af89ee29a21c3cd9d070e0dec5ed49a5810a027a4cdc6ff132f134c2e149918dce358a22dc45b220100067888dd5203a37647e480011321263e0a99396931b00fc5f7497d8dfe024a4add3af1ac525262388dca928b2e2c2558475096d25068cf9339096d24ee98b913891e346043b78d62914b3cf41978efe8573168c15c83d490d3113c66b8d8290ab1c0c8f0482d8c7e25bc68584f921a91f1641d875f0eee2642281c9f313be140c4f340c79f3a3a34063800481eb413c7018ff6815302a407a81be8e5b3a349288e2c8b3b25142f14461a00210f47fd440da3020fdc6fe945e876b2b7c8df8ad6854b0a9447889ff0a2a2822152ca0f142a1424502427193ea0ed20e2c5430a8217a42f08854814327cc4f2850b13c5014631f919d00a2054c974827112964c8c31c82a118e2315c26f859d1776103405080b704f2358c98f852d133502861388639129601440a984df17761774150804922a60fdc1ee85210c7e467462b8c7100e6239433d866f25d21c040e2931f0a5a1cb438c811501421f14152802111ce365c5568b49033a08040bd84608e5b09c44a581c500a2054c31c804922a613c20e2c271129601440a984df07ee18fc8ce8c5711ca19bc31c8bbb0bba420c0e246078c0e3d940d58f308c0f066468e45379f6a39740bd8f8c876b322c643427184e218fc4168271233a2ccc0288153097218fc1508c570e5a181c92b83b50a62139c0a3899b249614da396c27118e201440a991490c0d1c7e4c692828c0f09c4028863f233a315c6cb83b516924c7c473817b25d2266c4d743b584e218fc1da444587f64b842da42a3888a414213ec153216d09c68a780510bc21b14380809280a3471c02841019c0a3e22028c93b0c7e014413e810110d210b42128271233a4be42ce8b330822037c45293ad05461f64103822d045621f43038521131e1c7c52a872c92670fec674486980a2500413e4271a29609c49bd41018202229443448df8346067c73d427d914a014446f893b12664674380863f1282492c9d480d725f22394991827d0cf64a1c9298c57133525068ce863f18ae25f249dc051233a24ec948859c92770144925919d166623ba29bc83d0a6d24ce46f88a5233a18fc29892791ac5237e4a580510d8a492c8a785e1114a1c0446f893b12fa24ca49dc0830dc24f8a499c051233a252c599924b11df20f453148df9296014492588a50ed626a44a58051249622948ce8b330ed61d1e3a38a62913f34247ce4747913e34ea080c051114a237c4a5914f0bc21b148ed8083097205bc0b891bb020220ac3a348df914a252c6fc8cb8914b3244028483d913e346a05ccdb901711d1e65c8fb511be061c818472d913e4fd406980c91d191afe5c583b7803e4cea118c0c9125905d606480d51d3502e670a8dee80a3471c31f8175233a02e425c823100a222941508bfd09ce43f48a5883d02e20db435f4051846218fc0ba919d0172315c150807318e21484170819d1692365c39688ef11ca18e420291530cde2eec42790a910b60edc9a590e112921ffc3a388e71eae014498948ef935e455c4cd472d82ea18fc8ce80b918ae376c39648a58462) (q (ReplayFast.packedGroup 6 0x3b6000806509a2134c07a918f01d903d624883a50cf617a42ec867325ba37246b040ed9bae12441d2867b0a7e1504339863f09a2134c0b990ef19ae363422c4065800218fc07a816b0d4a134c36484d100ca1bfc00080ed02e618f4434844f0bb6114c1e88a1b06ce0cdc22441bf84ca3cc204ec09d1e01067640d871680cb000431f80f50d9205ac37f809300ca000496c819d28021034131419d988205aa032c0650c7e03d400040658c7e0004032914d053901960ce816b00024b6438986c909a613440b98064833b000426984d102d61c4c36481730dfe4b648dd819d0ed60b32071c0e3086905ce0208d5482d7073c0b581bf00024b640ed9395263e4e4c31e826702e61132133c40518fe13cc131c8c3219651b44fb41db89da432c0ed89b5252214da0e7c16b089e05ce24f8172837f00040b59141246605ac00092d9087612340df844f09da12947608f551f1a49047da41bf86761e5c42f838e833b129c4d04173800218fc1b8836d01ea1b24415416b89da000496c863f02d61b346a4416b859a432c65740f58b6e4c5c88884e281db000431f829c81c7101ca1140d18bee434438640658b520b32014c1af1d1500060008a2300024edc2f085eb0d1214fc2ec85410ce618fc24685790eba466c1fd8bff088a01d447e84390da200a498f90932272232c1b3833b050649ac8bf887d1b4236046ac889100ca0a1a014c02909d6000431f83fb233615e49db88fd0a7e178421c80e30cf61a1c25b8c0501a2263c4a840d18c7e466c2bc81cf115a03440408cd681c700041fd863f0af2466c47e853f0bc210e42f5814710be073c0689291050a20b46d040d18ade469c4df404da0f6098c1338e94802f06dc0dc8e7a80030724000401392523bfa002c005002606a40d68e7a80273a0c0d98f24800b3ab47a681a71f0100060098001127600a42758013005205cc31f804d00020fec9d7806f0b7a1b3c0a681590ede4bc430884ed0e26063c8dd8089011e18dc2b98004802700a4275863f009a00041fd93af00de16f4014801325e20534948876b262e10b432286ff134a15c431a874702d5004e0268029000213ac31f83fb275e05340ac81310ede4bc420880130c0e1234a0d80170a4e2bca063c22f269502e62c18c7712d902c603e864a80cb034403281851c8e38cc6448df6813b061472340659e0201947794091943e3bfa01cc5270381005e0ce8017013a06fc3bb87790ebe25fc01c8ecb1356382201cc83b1e4a21347084001800203d200bc19d1ea63ec446f8f88800b21f40c989a9018e2af40764001809a1b8426986c907f6001400b804d0dc2134c01480390c0e0004026863f07f600142dc919d10a60b32002c04d0dc200140588028807313b437f85c2800b013436486e100720244948876b00090246041818e800b00a401c86c9009a038c3738223252221f44bd8005135234240488abd14d645342af409196862af201cc0290d92013437080e30dce08a43ec8223040e000420880b90072063c4a2809108661c542764039833a21f43cf803881c725f427640b98052000403580a9016b1b2427689450e2a10ca054c405225902767728e2d1eca212c798403980721dac0ce80b9000a116c0544017831e020c00b4001809a1b8401480b10d92013437080010b5e0fec2698611005210a42b291d7013a063c505876b01c613b437f80b511dd05ae3b589b5135a117427b816a81c71b2401484ed0dfe024c4d48b43157a227a000c04d0dc200a400080b1933613b2000c04d07f6168c00080e30b5e104437086e709a61b2424680170c0e02c2071c6c925fa19f40118dc4816302c40718012802f063c0448016831f05cc9f140e384ca00ec2d18d3b10f62eb44a1818f0c92117453140b190fa06744da89ad08ba3ec47888e590b3a3d4a000c04d0b5e1b9c26986c907f600a405884ed0dfe024c30384110026101430884330ab21f642d7848d05220002058c6e109a61b241fd81731172498407180b102dd0a460ce879f11fa267467f400190fa067443b8879136a2294000807508ce267414889a6816b1b8436483fb093e0b5c15c401390fa02d47d88f9d1dca3e7c7168f651e62213410b803b0e9625543ac8fab0026166a054c76b131628d4054872c809b013407ac4eb0051013616a9269009a0fa40a684e307ba051c6c8802b28ee2574208848d169204eca0d852701ea400482f905501a208641d842d587d2129c026895d029a51dc8ea857d10be051c2089317212618fc2468b4905c20b54a0d85070a4e289c82f42d585aa2d22230c17f11cd0fa66f883e908c11916276802887d300a42148411009a1234934941b1692067c09a803b0a4e4a44800905f209225ec10c83e9005e0ec487f90550eca0fcc41d92f11b21118602684608b3b26ac87c44619b2e37c4246931721262d240ce819f12b64c7c6c882e10f8901360e4804d16910ec601f873d00aa1f043e883b0879339540c28f0e87630e5c93783c8809b013426983b1212a26ca1d8c04d094a00a4364897509a6134424684eb14aa364409d802b08220b5421480f50762400423090091ff6034c293891d283d0ec620880d10762417c82c8527087a2b021d8ca550432191482a803f1b5a4a4441e42d594aa364409d802b1b2e067417082d50762400423085270b390b5682f90590a4e) (ReplayFast.packedGroup 6 0x24ee293902c91a305f476c4315826e2342135c04d1fde3f4c1358e9a83fb0c540fe49338bbe356a494c62f213a195a18ac3150409249e7c5817b1cb524763b180369227046c08c8069269923f63be81c291eb267c63248df8cde19d425848d3888648e2468c2f9217522e62518d8285470a8c21e84431d6d22ce369944c915b0fac23491231139229626984d100e9228e6b28d74913f2f5c1848b90816b02d460a489d87d6131a44dc1090ab23c5a444cf011ee605fc723487d80d6234243dc753265921e6583809518f121de0bf8f8a90d32f2460a8c09091e2e5a42ad0cd220d213615491d31989212e5fa809515c90cae913832b16951ff686a8c428e871ff4588461b8c361d0a239c47308e2306a424cb51184e0c245cc482d851e2caa36bc6d70f351e4e04a84010f25206e31792911f72477a3fec09518f9188e29d862311091f665aa8b9d061231123e2c371053a342c7f647ab8a1630d23d1c6c31969186e1b08b608b17186c2c58a108e5b1a8c1ae872c886b183421a478b8b0a228a3a1cb8f06ba2c6a331c2330cc636122eacb9d0e86307212bc23704ae1e2c39c908b1091139620085d506ae13923cfc35715d11e5ea4e8b9c8edf0a3c596466d8cda2cda3aed46d25be14da3a3cbe10a122f9a3a1c48f18891d061e185328cd319a4601472d8a7207843d1441b86ae106a32ec6c70b464632272c65d09c91c367d18e4b02f63dda333c2090ccd1be672e903103163c62334c6f917e9199e14186ec8cc34df42dcc5b90a16143c60545b9a9623032272c6670cc219a42dc84e48dfb2664675468b9332330a14ac29518d519f635386e88cd735fc42d88888c9318d49fb46458cfe1bb231bc0c920da48e22edc5931a19174681784931e9516e637e85d08afb2eb42be4423814a027c94384230c1a021e043842e8b5f08f414d459da5de35d22cdcf071f4605e47bb458392de312a2bfd0e31f3915f676e8e2502fe3d6a22cc459206115e62ee85e50ca115ce86290c881af035c7f744619b2211846cb457187563d7c0db8f1c8adf1a14305829c8abf12441d289508ab32c9c62a8a5b18c9152e10b8219201d0d7e5198a7506be290222ec54b0f5611722a5c7ab1f6514f60ec93ba88a714947b243f588a60fd49ce44538c5e114c9ce85a507ad093e818824f200d119e4ac928688bb148c7d843ab835606c479641ad9eca3a340d68fa480ef01dc1d543f587ea113a22dca21247111667da81871e311146517857f138d11260368ace888f28f456b837715bd1116549853d154505ae302816a8657489c9148aca86370cac421428386360a0a21cc29f13e22bd41ae8b5e86b710e41ad8ad906c62f6221cc9d7137e0d644f8443391761ba21f4c21921fd0f762948cf083f707ec2478cda877717742f286568763354488a42438c5e090c89e43a387463192132c26518c90e8e4ec892713a90e7e6328ba506122d6a19eca49073e294a19bcafd179e2e740fd8c448577320404a8b12850f17842ec8d430ca109962a58c2484c70eec3fe90c283b70f841f39042831f0fec32c40b5972e0c245a740338d9202d4343890b031e02d46b8818f09a202d446985e10bd2176433984d30d9213ac0ed80330521076e05a85e110be09940fa4033a5ba00ca0cac1730cad063e05a84ed1bcd02d605a86c9000206540c786a51896444c275833d27662aa20c7c0b5183e063c9d980b5187a12e405a818f2926076a121d38908a1076e1a78ab719e6341c2888b1308e21a6c65e920710c61fac24283a50e82340c1d68c8109da258a0cac0b5050e134c36484d102e24b641b686a5133605cc3b58a6a831f0cdc05ac19503b6098c88984eb050e1b24352860b06ca1c0c05a93952782371c42a818f07464eac04784330c9a2fea05ac19504c61a94364828725b2134c26881db02e60f7488984eb067a1dac1d886c9032a076c13186a5222613ac87b828709a613441ee8033053202d4345824307260d3205ac4d303b6098c26886a50d920a1c54181732226182c0ca83650e06024c459912b057602d219ec703271e332419e824287bb1c0c4cb4267a0ae4a7c7f341db8002099a0cac1952766076a1d8c89b09ee22720edc19504c61a943648001050e111c26984d102e60f0c8a081710ed6076a131c28725b2436a0cac28704c60db48898d790d4a05c44cd81950d4a266c26986c909a205cc1d8876b07b90ec60b98a6912260ec21eec9a902ca241a0cac4d30d9213440b988f500660a641c8819514a50ec6019819505320e4216ac297053201d2143c28727660b5419bc00118950b5e9d98c2485ab0a1c00093b3188613dc8a08c12850f098c14382d505ae30f216ac263050e0ae627c9492850f30ac1a782870c16444c275913d18a20ae4559850505a90ae627d84f715210a1e62484b908e20ae46838ab70d36144465e913d050d0ae627d847109722b1c34d91ed10c61fac24284f705710b8627c82d78a0e29a216ace19196d0ae61d28a910e8244f455f888b14fd0a463058656850f3204301870910c61fac24283a5075a1d046814283863201d2133cc43189613ec538426580022772131c00113ba000463441db951613dc55741cf890e19ac167416b8bfa2bb207ac01d293503b69108e5c80cb08dc3a140018c7e00040328541231e03b44998491074a18fc88a8d8d19a5))) (q (q (ReplayFast.packedGroup 6 0x20b457242278ede2b9a061c0c30ae2067c79041fd80161b7417141dd844607720faca47158a0c245284197834a15c2014c19703ea00a47af41f58332068c74041f18a320e145cd41ef8cee19120f2ca7506c229020e2ca8f0a2a2a920e1ca7f15322afc4cc8ac680330f9c00c4083826a020a0cdc1f103d506064a381fc82fb05e44c440c383320eaa03bc0c300ed016609b8058808b1344022411789ce0f12081c3770fb5017e3558b3a80b70f8c3b44059841a0c4a022c8df0d41006620a80cf266a32ac236400b9bce006402d804500b235cc0058018808b006402f811680170c5c0058981008e011402185410205045e0058981008e0114021867b0d0e14fc2a0890b09c21a3c4b9896512d225ac2c48ddd0ad1040e3478d0e80bf0064343867b1216016c02f800b09be14ca00cc1170032040c0e190c0822f0064005867b0bc214fc2ec8541022e19543938a2303ea319462e8deb03ca13e42c48cf4822f002c2f0853f0bb2150432b85b48207045c00c817d0bc21764328810282fb002c6d985b8822f00642f085d90cae002c1d88dd70a4e360200cc00b0922178429f85d90a82006408b855f038a36cc3288deb1bae34b432f841502f9045e2f080190a5a17a4344853f0a8a06040f7931f191e089c9dd80df05d252842658bbb022e066a113c5eb0d120d2c2ec867b0bc21c9c296800b0a7e150432b85b51446045c1d141ef803217640c085e100161a2429f8545038a4eec6d982ef0ca20cb400c8181038a14fc2a293bb0d120bbc0058982830300642f0800b0a7e17642a081ef0302195c2ac41ef8016178434485d9038a50046d984e70ca2208c1b841c58bc2176432b8103801625b200cc10309ce14cc9108019202e070e0058071050e16da081c10312ed00662f0800b0a7e17642a08657003216d41ab419b8bc219ec39382a4820714cc06e8ca11a7a03740819395214e0062081c6870cf612c42f0872703ea1a242a0854302060c4466b83db0d1e264424883a511b232520cad25b05d105f61388c84822f36046de817d1ad5006600585e10a7e17642a086570b6a288c4b88c648017002c113400f86b20e32005c99d22e607140e1853f0a8a07bc344800b27760ba2005c00f00b6006408b81c3248e07bc00781c500162202007c1c303de07144e78de7038607bc68f81c50bb2002c24883a50bd2491c0ca92dd001e351a0cac57b038619ec33981ef0dd623341fd8d1f038a176438c800b0bc21a242a085430a42133426b884f032a463c54182e90872066a0f7c8cd03de4b8c373800b09220e9429f84b683df070c29f8545038a1a240f793bb05dd07be0e188cd02b245c20e1c1c5119a1a240f781c305d219ec2f0853f0bb21504339865713421baa0e1c8cd0dce35bc51181c30b3907be0e2869d05ba157c005867b0ce61bac0f789131a8d1a7637188cd0dce288c6b7859d801612441d2853f1b1a28721abc1c306ad15ee33985d9038a1c6427944b79b1a27a2113c00b09220e946738226838b233401981c5119900ce266803286af12441d2853f13150b760058227892214fc67041c389220e942ec8545044e47720cdc491074a352c6db8d291a661a746da418393ca26a428889de8017266c00540838336070a005c99d06ae002c2bd8033263e267c4ce83570af600cc005931f0306020c33d867305ba1baa0c0c1532161002e4ce83570cf61a1c2a085430af600cc26889630302002c25b83d52522335a2bdc99d038b0d5c2f0914f038a07d2041c99d06ae1b9c1fd808302a6136c4ce83570bb22544019899709da267a041c99d0bc2453c0fa83570106258c01981c4810726742f0914f03ea0fec1ab867b0d0e19cc0e280331216134c0c08a83010616720e2c1c50af52686114912085bb0b74276499f970e35ea16ec5d90ce6244c16e8718933b23344cdc357039123361ab85b9919a506a1abc67b0bc20d5c39381f5099a07142dc497789220e944bb43578cf619cc29986e906ae1bb24bbc5e90bb225da1abc1550bc217641ab90a69147144c606459d8bc2176432b919b013d06062ce92ef1aba06046a041839aca228c69181831ab9265e33d8673263e4bac3764357a02e195c8cd425786ae095a4c7c01900b604524c5cd8d234e2bb2411c9c51045260602f805d15dd21de72d88771e290ed61da8b1892fb18b44ad4927828e08ea3e3c15f02ba2f3a397ca730982299222ad28b0f8e11520bdcf811f4a05ec7274551a436260217fc64d0e5d0be66f082f905fd06b62a886588343249c7d94197835a06840cb8e8287070e0c524497b957a29c24bcce111e4a25d60bf8eca92df29045398309149125b629f85410ab316d42ac8dea92c743ec6918d75031635024a2c945217525760b28a689287059452e48d19fbe378c7a6459b8b36250c4688ee492b7196493e865683e308a491f81f090b7256c52e470d80020142121cd7f080a216c121418983121c324adc1651561049e36484af11be12c402386a1024d256631882d50cad0f261e48faa92ab1b2426691e892a31b2435291f100661bb24a2d01305ff0bfc7ec4189831252b47b2418982fa062470f46f39f3e3dcc0bd8e46813b1bcc9ca809c90f731ac5af83091751027604e8f9e8de71bcc7cf480f8a3e21ec407432da22a36bc19649439a7e06047b2424b80c6092c716818b1dc9) (ReplayFast.packedGroup 6 0xe949dc828f08f614b4803428fa7723bfc0999001063214841bb8385252238fc23c90070a5a0a3c8014385a0020ddc18c83e70a423a6c0ba84690fc21f743e189a3075e00240da80aa86ef10ec9ba84431d350c662088415267a38fa0d1c1471e7905b60b6819f1e7905b60d18199034a3a6c7b78fef028e0b3407c917701123bfc7f5816d067620c47f682c513950b360a3929101210a3e2498b82845f08bc4544285850a3a8421e8ea2850b110c50b424f89263d0a11cc47f0599076e119828f116907163f8892280c3182c2f54043899a010c3a689210de2055410491710cb101761c988970509010e2d880430b661694266836900c22554299883300b9018600f84f111250176180806080871334021401f86d201749d9801f0d92198406fc60d0c5e17c489e401f81be14cc0e280df003e16c42d9853f06d20dd403041c5a76601740e28425252248d433041c58a5e037e02e801f0b6616c426b86e1099a4ecc9c180df26a22a0c89e853100e626f40e240dfa7661334664866080bb007c2d885b30a7e0da402e93b30a660dd43308061874201840a4812922ea211202ec01f0a7e133436d90f70cd6198200fc01f0cb215e40ed84350c1a10bc328863100ba4e849d183b70779017606f92c2803f19642bc81db086a14d426b84d5003e01748f3401f8cb2076c29a84d50af210d4306842f01be22c411293a1077a007c89d41db83b608e426693d70cc1076e32c860d0ca218c42998f2b22a905ce4fe838506ee2f6a017c4a1093e11d423b868309a21b24269817300661334246843b089a17742f784050e321cfc274905d200e415c8268f55131a076c06a8787005e1f2c3e8897f049e081c02a8133026e3c6480f831927d1093e269803309a2010450588a5049e397406c8dab0135164e6659141193515462ec8cc68a071334028445f9fba197a172c3e1082a0b943c343fd8aa220ea021c043224d04be2ec812e87f3461433c43c588220e9499c841907fa113205fd09715d90236045808d017d0cd68c384e723261aac31293ff0cb218ac9a283f9003e16ec035809e865b182c37f918709ce464c35585f10c4907de0fb866284db032421f826c8627318c4ed831317d90a961968918837f150453440738a6606fc028844b054a29c42258533037e1c04039919d031e0a9438284f106ea46740398c71066a0d8687e829a866b299419a845e854b014463891c7054a0d8487e8264854b18b4039919d031e13748e3870509e218342c58192837f112c2818533037e1c1427882a50f8e22043b741bfa38e181c0c9931f252206fc1e2882c8a071c14225850309e20cf438183750cc1140e299844b18e2471c38284f10c0e064c1b0817101521912152c70515321f6c55389bb158a140ca518785054a218c2c982090fd6204c55f861128a108fe31a823e86c30d84303418f831e25f22afc9f30abe27921d5c76907551f1e3e38aa0889714cc266844b00a20f164158881078a29da440c91911aa1a6c54a482b8ede29445de850d177d1dbe1f185130edd112e225882b0a6520b65158a0d0a16284a415c4cd0f56252c3cacc3510461e5455748238a1a205628b8cb28f571f6c3d58c428fb733b4561850d19f51f1e28c850b155d1e562848a8a8edf14645dc47698a261464671454d9f4a067c7a6440b842a3f1a1d8c62f0815065e28983b08187065c061444b8e0a112c2a685328d0f17840b7454d899a4ecc33042ff85fe32b2225c44b1261111624e8c5e832b3c149dd8194866b0cd434384450a12153219ac50d0a220cd2032c2ab00c9174e0b3869b05560d54384801110ba174c8f246eb8b0e23ea371d09705b65172046c08d0af519a63348bc683f707ec63246b38c5a520a357c51313511a8687093c127b51a761b293c70d3908d62c982348d3b425c3ca92108d1f057c4a1468d82be059452b440fa1c2103a2e0c6c50b811a262848a668d0f2a342848aa28d0b29bc52481f7147d0d868bf819285ff14641b041bf837e46bc12541bf837e06dc869400b80160bfa121c00b048519ee00588b88ce7002c8b544238016108a2b7c00b0add119e00584668cbf002c94a4655801632922e7c00b0b9d015e005805685e7002c179406180160182139c00b04e509f6005827c8917002c24546458016259a193c00b064d024e00580928be3002c35745c38016170a2f5c00b1029023e005808e8bd3002c4154085801602122f0c00b24c109ee005827a82a3002c0a845df801642da254c00b0951176600592928bab002c7d445b980164a5a2cec00b2431162e00586848af7002c2f8457180161a322b4c6b30b15157e28789de8ab3271c83c89d08a8b17545e7445f88be2ac219acca71762325419a8bde8a872c945a28b21091e2cf22a0c50f14c514fe30692d28a071a4434d8cdc89cb144c53844e182be291a25bc5df0bce1942258c16509c9124604a88be87c729342858a4e865b0cb41e2cc490763143461d43a38232046c01183a2875733ec2868cec874701c41dc438d8f8e257452943618a36302a1acca3306c629d21abc51315f90cb61718918838b0714563431790ca1f5c883431382be240a188c311141e143450a43118a26146450442e38a26146461641fb976a07ec5f242dd891e274a152ca471532294456381f506c2042415485f70a050a1ea00823a84e3)) (q (ReplayFast.packedGroup 6 0x104219428380820a0a166c04105a90b260208ca2856f01049a842b58082194a147c04111750a26020930284c30104881422d808222c20f3c041115d06560208832804f010401341818c5a183432b8651045a0604070836083034adc0c084dd276618b4306865107f6195c1c48f0509bd0606299845d0c1a18b432b8651045a060426e8a6b256e0e2419d92251e0a04b43b54181830218b48c94181a7660acc8b7862d0c1a079c942834b03023c140ca85ef24b60984174822505364b749a7865083cf1374104860d0c5a1c0404781e70d9619520f3c7010c5a18341a2857b080e023c159916f03cd090e294941a83cf01043068f0524b60bac17480f3044a009c14d81e700da2232023c0df048501061448041008e113c4824289808e010441e428781260baa13cc62d0af505d67ed82fb202104de2ff8174813704dc04d4223a07210fc81b40b3924e181a03ac70106e900be367863521d247d4a1d822307f600bc26780b300ea426c22680db0bba195a017c02f0b4e05348fa93af0c6a47d401785a7029a1b8422685ed0b8500be8fa863504f200bc9d74279894219d48fa8635091a159c0a98157089a214c84785dd228a13a478c904d20ae1fcc7aa83df072e35a2017c675005e113a059d1f507f643a411186cf0c6a50ec2669153099e47cc03a844d089e423c2ee80b30e6a497c33a856484db0a74685800084c31684a0a425f84120ad42b841a391ea04920c3c6c523ea0144377417996a62e6c1848c3682eb11c4200918a82db10a438f41698b6e405c14341518c560cb2094cf9f03323dca042c9eb13e500d60428034824b0a7400040f784f215ba062c551094e471a058c603114d02b60a4814702520adc175404981e2012409540aba26a000204fc3eb2501026e10682fb2175024698b8033211901de16f92e4801315e46084001800201dc7ce40018136027c7b780ab200605b4004931f1dfe02440c392911fda400474d84430a4e2a144948ab500021c3427f409f8156400c0dd80091b4a056c04d857f1a124bf4193801b00da027a055c16d00121494535409b801225844f340998926148c48d408183ae15da03fc2bf07f901f636486ed20d2211203bc0090391019607892828093129c25081508027031422d82608013401c0048f3d0a42004c801852d028e3e748008eff02da034c09d806500ee0b3474d8049094a3fec1f0826d11f901de0328013200614b47ce80091e7a051c77f813b2002034c0b6852103821ddc3be87c90f9e01dc26584a51ff610f49b393652632097c7fb407780ca004c801852d1f3a05b44d840658026400c0048f3d029a123409640499f3a002479e814d009247e47b74049827605e40584013897214cc009848d0012487c79e401380123cf425c85330292425400984b90a6601f40248f6f1c7e40041f580091e7a052425c85211dfe04fc074810d090611ec23e8065251a3a6a032c0e900f2110c0d78b9500ee4cb440784110826105c3a8874f26721efc3ac876d1ff650d40b48065079501f67b7801320020fac290929100063a6c0ba844300fa06bc31b80ab0ea21d543ac8c4f0fca1ef4235851f0bf218640248eff005604fc338889d098a50d434a86b10b3e0c3c41c401380123cf425c853320020fac290801301ba4a4474d844311e23dbc0d7863708220292009c0091e7a12e429980490026016e07c91b88093068c004d0010012016c299400980fe3a6c004805b1f3a369498f81531ede110c920848d09323fec97e809307e60124011930c80ff4a44004805b1c7e020403f857e8103002402d8f9d01a604d40b6852103821de44bf8081266a02647fb841126723fec29982c3263e3dba040c05b00f23dbc03fd31f0a65002602d8f9d01a604d40b685211b46367c77f80e700fe38fc04881c1108e1ddc3bc877d0ebe25fc3ab87c10f9e261497d810b08de1b0c15487e90d461d1441b87e70a6612e424283e7082a2cc499a809b0bc611b400485fb01ee50ba03fceff01ce016c7ce80d302da14846d18d9f0102400c03f9355129e05e43bb90a30586365442389a3092e126c7fd82a90d460fcc3a287e7090a2cc410383071fd60564505828e80ff4a4402d8f6f024a126c24b80e71f3a034c09a816d0a42368c6cf8e9b08860c640e088470c961ddc3bc807f134620341448757015a042c15487e90d461e6443788090e460b2428e431980b6401c09284991ff60fcc2468f9d1b4a061c7f681710682490c21690e10ba9049602d8f9d01a604d40b68521269220ea040d42b00b7148480081251ede03bc803852d200606ac24983eb0e3600dc3b0876512fe1db43a9805b1dfe11ec18c8e3f268210a4040933914610c66077847900f205fc9798169065e0d4419482bf06ce3fb202dd0070a5a400c24981251ede03bc0d580370eca1d4c2909001029e263c6508e3f08f2016c06c828f91a63a6a02dc3eb027200ec24980370ebe4a0410387650f9e231c14784151fee0fc48818ffb201210f42c8805a851f081c98c846d1ff6167c4549008824b401c9dc8eff051e3fdc80085210a5a400c24983eb024a3a6c0ba81b50b9220ec7fd876526721f3c20890ea824b4ee477f900101b24a4496d93751c7e18f421d8479024a10449f79370824b0fac24980e7026600ac01d846927ea22b43f08763024a0c2c8538fea851f) (ReplayFast.packedGroup 6 0xe40168fa303324c147bb40e9807200b4982827480ab00b425c8533283500e60168fa31276506c246807d005a3e8c290902d0a66034c252902b007e0f840748f07005604ec01c93f500aa10443e8813c807300b47d180e91e0e04ec29984a52056132c0a6902d0a4212341038141007251ec0cc88ff1eee00048bc821720210506016853324d609d201cc3e100fa00b47d180390bc61ddc20887c9027b4d9c9989027072a503a074c02d0a66129c6e08092809305340168fa31b82050409d901100923c1a03ec02d00fa10ec8168533087a084a03ec02d00cb3e8c49d941a805b01940168f070292071c06e8dfb04ed00b602d8f77005a392c9488eab035e26a2016c13d243e1234817902d07d6148c783805b1eee03a40869479027e00ac06782252666104499c902b007e10f44d4821d03621f84811846b00ae18fc808807d005a075c4598fc724ba40ca112c74b043b04f4817902d07d6487c24685231e0e04fc62784c700b63ddc3ac943501d20434a3c802b029226a40d881af20463aac02b80d920221c3ca42830904c24044817821d044a08a47ed80012066521401e80cd07de1eb209ec13d039b14b4818413da38e1294815902d087a0f8401f84a1094e12340a48dc1198e03140a3802301f60824783802b122e000406a82c9204e1e1c3e882e7039a404403f813c85cf00ac6e085b90dca152c808813d827a0152164c3f71716001c2714213974640aa03fd011041a085c10d821303ae3f6c7f690331f8e01fc813427780b63dda02bc05700d6429a0ebd0110426075c7e34275828e166a12dc0d32059075e808820d04363f6c3a49032805b3c1c01681df20221c3c173821304b621fc8db41a987e6243c2528f4b091a055c16b8dc105120cc472580d9205a3aaca358443265a1d443b1883b01263c1a078c5530da901fe0eb8557074a08946e080e1056a40bc0788f0728f20b248088155217e08bc811902b0aea17842ec8f771e9612540d4807f063903c615a902f01c208940a780f101e62e9c7a58f77259640ac816827704ea1254755800512990b26182801b00460b2497241d983b21b5216ec22503cd0b6636386cf09bd0b3e167811085af136c36484e2859f313c97642698a66279a01cc0d30071087e10f81e684ab19fc16c867284a33b240bf8e0e849306ac764817f2522383a0fcd14114d630f42888c0e83c70b744f0419d93be078c4f28509033a278a0f1c9f30a1e27920e9c0ef11d500462a3807b00224f3c924401183a62bf403d938315ee00445b081e30c361f120f1c9c9145628bc22885590f2209520e9cc5109f629da008c07b0022184c0e983f115fa306403d801109ee4e0c62841d383a62f6a008cb6103a630ac0f18bf106262fcc2fa84710df62b7c85a9079130e004443185850b0e100c5e98be323ea2e4c3d18be883c730ac63785fd03c62d842a388f31a261c24431879d03f207849178bb305520b3c50241f99602144451e41e396c230ac238854711e601ec29c86fb03c6346458d8bc5055207e468b88cf1976500a0fccb1b08e214e437d81f90b0a343440c92cf10a633ba0fcc2a9163611c437d91f519de1b0c3968a2e83c71bec2a38c2b11e611c45b0807b03c641e443188650dea07e44c3858517561e8c18641f9919e48345e141e387e217cc238854711e61bec56b81e310c61e8c9068b0b10a62c520f1d1830ab1074e53b8c2b00f6059c0f189d1138e28ac155860106a208dc27d81d3066628643db93830dea176c51641e3865205c40b38c2b00f60d4c0f18b61078213ec58984e706ce3dd20f1c353065205c40b3836f1eed074e2e98a2e826f11c448f407b93e601ec6038c2b21322bda04bc1f90f1209a203dcb6916e601ec6b688190e72025a03dcb69026e2dcc03d8807012f502427089d080f716142a38b7311e617fc1d6840111b6237437a87d71bca10649008215019e0fb4128807b0492074c3c087830e7a1d2c0f180970fce1ce4a088a4684a32dcc1d685ff0fae48042008419019e1bd46f285210a8e23cc46d88dd0a722214320861508822e3423584c925321f7c5c7897f111e078c3f387eb0e72218c9f0870904a24bca0f1c471075a220c09f848483a7074c12481e2826f2dcc20b8b6916fa13dc5b784710a8e23cc09b8dcb05ae16144458b8d171e182c497441796d22dcc5be854711e60eb420084b9098212ec5ae8b770d92148c4458a4b171e16148fd42d796fa118c5b4427184de47ac1388c2484df3164615826f04e20b5a209cf05202d09be1388c1d184a104c61081c50a722d445cc82a91092309c37d834f15ca4adc13784730dad104e4f08c1d14ca057c1388c2510920c7c30586ab2302104c27386b310961a8470b441389f6307a138cc59185643f431f829d04e20002203c3c307fb140c29943f1880a122a1efcccf07be2de45b38acd148a2e04238840102be2154a0243df87be2aec2898cf487bf04247738b0f0a2628ea187cc8f19b214ca16ac30f00e20b5207bc60b01ee195a1e5d21f20ca124c7ab43bd877a294c2868bce877b45345e643b789f229aa1d7cc5114ee13ec6244385828e024c08d8119096601c48ba437796b22d721b0c4e518850d162668740865f00bc29941258ffa0492017c3d1005d0c9e296844a84bf0d9484b40418082097a18cc04112b10c3e020866685ab)))) (q (q (q (ReplayFast.packedGroup 6 0x40e2a7834f06ca08248c089e913e6275c4f7819d0a721a4c8a089e513c6274c08189a8807f0a740908000807b00fc01e8fe281270554049410f84120b52086c1ab03a5042e1138c34819f033c17240e9823a093a072c37911ad034e1c6893e814319dc12a409f8d2e437a01ac08f0069026e37d879281331c0c32f409382ae2182041cf19058a407a040c2f911a101fe8d1842280fb0ad42974077a0263c2481d9035206e40e40a28481072e0882032d01320761b4c81f4063895e028202cc85b0d1e05745f5404fa522013a02ac75f013d014e474816502ba28e2027ccf71b5214da024c6c900661bb201cc0d91a7900b60bf9434802721f40e34007800e004c75580c92059004e94880071c96033c8164007802a40bc02a8015000e17440168015205e001c7a580131e0e039c099804f00a6018c1038039098a1c6c3fb8757021e0afc024935b1c19012602c80488073018c029802d009e00e43f08015205e001c7a580131e0e039ca3c8065118e1304299902d00fa01dc755407d802a40bc0098f07000e3d2c2e490eb272240aa03bcc6120661e9c10c800080cb001c02c80491c190166003805880c7014c0278015205e001c7a580131e0e039c099802b00760ecc3fd873309821d7c01b853300b320d4a354053809e005481780071e96004c78380e7026600ac01d901101363f6c02983b30ff61ccc18a84c10ebe408c01b853328d606ac06c827f22fe3dda029d011002a40bc0038f4b00263c1c09981d7204e51e426287f50fee1d7c3ab8939060e4a2a027c015009e40ba01cc015205e013c0038f4b00263c1c3b18939002a40bc627813300564e9408884c7040e0c2c3689011238214ca016c015005a00e400384af13c500b600a902f00263c1c01c8053206251e40038f4b26721044214902d1c960fac02c80631eee00b43a587e126d611a4755843b26e900b600a902f000e3d2c0098f07026600ac3b18c4f274a24e401684c680c7039c0d59347225200da02cc01504d1014e00a902f000e3d2c0098f0701ce0434027c3eb205900e600a80070ba100b63688207061647048084015800e3d2c0098f0701ce04cc6df8dbb007214840278fa304b600b400a8053108e07043bb87790ebe1d5c41d92fb0216123423786a305520c1c96790110f364cfc16582152065014e02980592055014e01c804f002640b4031801500a600b47d1825b0a42001c7a58f0701ce04cc21e8499125a048c755876526561f3c9ae40598026013c2cd8063272a0054000820b043208447ed903301023f1a00ac039009e3e8c12d8521000e3d2c0098f07026600ac01d80591d5640b400a86710ef6020a02cc059205a00560168039009e3e8c12d8521000e3d2c0098f0702660f841f683e7205640cc813839900ca07043bb875f10764bec246801480cb013c0098063261e116202cc02d0072013c7d1825b0a42001c7a580131e0e04cc015803b00924d62016c02d009f073401c404980264a440314039800e3d2c01c81c9033e3e8a01cc0071e96004c783803907ee0fcc8158049093220ea024d027205a001c7a587650f9a4ca201cd02d000e3d2c0098f0701ce04cc015803b00ca055c48784e3091a1b4409187670eca1ebc0249011007201647ed821f0002035410b90ff07c240ac2ad81a88093001c7a580131e0e04cc015803b032a1b9c000903301aa0fb41f44039857e001c7a580131e0e04cc015803b20221c3c16e800101aa085c87f936107da409c3219032805b3e8c003819f1e95004e8168013007201247bb80c101b23aac016902f000e3d2c0d380ef0ba2110c9928036805b004c01c806d1b8200b201cc039002640c40a78d728073001c7a580491eee03bc01d902f02720fac01c804f1c964a043af85d1035600da027c039002640c481780071e9604e40248f7701de05b481392911d56069c44387650ba200da01cd031205e004c0a78207009e01dc725816d204e01f42088039206622a4191902a8073086c01c901080fb1c7c0094077840e004c0a780770822105481383a303ae098416f840b206501de027902f07d6001c7a580491eee03bc03b807d08da17443f081ab123901f6009814f24e501de009814f24e6013c81783eb000e3d2c0248f7701de004c0a785d10356074c01b859f0eca4a0c81987cf00fe08bc98c902a80ab148c816402da062053c296802c809706ac04c4049a772004a01cc215041e3f1c03b8fda80273e8c49d8012805b0b5c04940138026054c0038f4b1f46067c6e0825b005a123408a931f0126008c0728f7709462614851902b0eca40c40c487cd261e40b4813843d26cd00b67d1825b0026054c0038f4b1f46067c6e08115263e024c01180e51eee00b481582c3093206244c290310eca4c3c81687cd2652409a016c3f305b2213a00ac0071e964cfc8598174802714cc7d1902d000e3d2c0cf902f0ba204d406983eb059d001e0168fa312760154817802d1f46096c009804b07e604ec0a68039005a3e8c6e092e9260a04ac5d180151e0e3ddc011801b01f603f42dc82d90c92253c00386df00820bc43874013805a3e8c12d8055205e04ec074814d007201f4815803f205a0f849749305025601247838f77004607042f1802b00261ddc3be841126b23aac3e487cf281e081c2359027072e10541e38e4b0b1e282c1fd90328277) (ReplayFast.packedGroup 6 0x37c53b80c9135205441c28a33066a44dc48440df8c5a0cb206dc0d514ca4e0c06d8a77230e29a4337820911ca2904531868914d211c437d8a6d14e61a548a6919d0cda29bc3758a4881b7035453481170a810356273918081931c8415240998dfe037a037d19d14dd012e09e86f0806f0d3c5c4883103c900c60a48e1102ae396c077815501aa012c2908e5d000201bc03880db029e02647008d271c8a0fac2498995006e12043b28e550f9e1f340188411084e108487582731be9026672c80db01de124c01b87650f9a035402585211cba0004037814f02620fac4ca8e0909020264697802b1caa109c064842104e637da025c1491c22046c0258e5881ab396408d83eb01aa053c06d814902aa04c4086411b82ae396a086ce111c12391c01d80ef0056085c249915c819303241f5803b0886124c086908106164572073c1491c21036e0a481ab1c2100c670084811c824ce41dc80311c8502660388e090902395499c83b91cae00c61ca93a6804b004c80b93f103924d8c0e3828901b2036c073811b0266009404c84e7033600c43898715033a112435081c19112069e3ec835712dd06760ce8461237605c49e08573050106761b08c688337425c0f9844903160f7c58b4099a7e237f48c080ed0892358c6004031804a039c80b826d000225ec28987fc804b04cc08d80e701b6071c06c93f126c60a240e48013202e0eec32c8933060222f430585bb0632460484b917309ce06740cd8025006246ec606815f0a26385c4ab8c7480631aac30583bb126622f40d382410d4207fc9ed93d112560d341ce82630cfe12b404c8030834f05c41c38e9f035e3dc2012c6ab0049066e3558a63004b0a1486183d528ba00940cd419d860206740df81f4833b0c040ce88a31831067628d8c49027714442898c1882670dc421c8006825b06bc0d58e7a81cf069c9b193f1038e405c06d919d12fa16f406c82890392004c073811b0385039e06d9017038e4fc49b1801301b20304144812d0236039a096c0db202e4fc49b1919d12fa004c08d81c081d346748a08af881cf46744be85bd08c2062c6c8836b1b1243f4a379323025a080c2a483d91be2039c4b780b5036e04ea073c13301ce00ac142819d01d2329c2c68944838714bc8ce84e7038211840c58d9121c246ec0b887130e2a4f74a37932304e204b40cc83d302120ddc0ce41c183520704084890d1e01070660e8a970a1a14442c941a996f22914286851116ea45045b641a7a7e2405c06d9363233a25f42de91731ac6004c1cf901e81b7071c9f893630512004c06d83c3023606a48b981a723b506a63e986f10d4e4ecc8ce919881b7036c0e3801303521bc400384390d4a425c90286ed0d8e46620d4c1c900260dc44aa82a481b74fc49b18289202e046c06d41a78df2362467b40dba2e61be40d381c9099a45cc6c3836b01b633dc19f91fd0f5616746b141a7839245cc9c1840d010d067e55e8000831736446cb818b000d067680d8ea51e8a08c480c419992de062605a85110fb105d69dc883082e71ffc4af8c6482db13cc1ee416b982629c40aec5111885054e3808278829b4c34376408781da2fd40818cd928fa055c0434135918610c44e689f9138207849b181f31f95021e03e88c30862040c8c09363202e07cc0008b4d02123824776824d15c101f6910933b0c26021a031d1810d7e1032018c081107a0134590400b808604f437885b1243e0afc2d5801f255616942c281ef06d2038480b864d0c9e053c05281dd05da0bac0ef81d9069e002c78293bb0062018c09a8373071e162c1b283b1029a070c03e8cdf1a222c6c39b8c92829b05340a9815d0a36326464e8a9f192d057628d815d0d3605ac4cc90f3197d0576660873715fd054e28c8bf6829b054c0a68bf70a2a29e20a9ca930a2a2a020a6c14d107a2a1a0a6c3ad133212f4547414194da29d4532899914c104d614593c10482050409a837f028b05cc5244135952a04d40a289010e6e02541288249153a124c726414597ee14642858a7a82830c4c0a08f7b12023de47908ed508aa3dfa0a0c173088e2f045d78737176d025e0e8809680f72acc03d8abe827b14cc021813d214e038406c83f4827b14cc297813d02aa0a3c32c819502720a3c32c860b2746194209ec53301c2036409e80430cb2169493888ee827b4ecc02182fe80fb01f428b8c9f0d1631d203ecbf70dfa3332004c4d509ae010c298807d001104ee1118eac81b702dc26b80db202e14c206dd3b3016e135c02186590a620a3c06c83f50cc102de02193b30cc204e418081391326182c26a84d700860ec45b5892e801319642bc8009059a48d406d8859016e1ecc5644139803e13c2066c0d5019a3962039c0730a6104d609a81390a2614645834139962214345854135947a28e42858a36805f0f44017844f095e00e429940478c1a011a095c10304de3074346881e8247432ca0d40ed8822040c07681bb024603b40dd946d01da06ec29b81031a01048e92189131bf104465348b9d023e30b2076cfb501da0254208918127e20efc08840ed882203b47da411d91ee2c3a08ac41b2842202c88d8ad121e228ca081c1030a9e0d940b8838d1f190446576916315c9040e088854f041206741a78365137e275c11b810313e6186496289d282071c844a581028223082438b860b13d9)) (q (ReplayFast.packedGroup 6 0x28cc55e8389001d013e004801f14c2299400e8a7518a6219440e8a6f0c2e21c43eb86030dee0ffc8449429048e28ca006c00914ca007453a801f14c229cc8e688631026013c0068a711b9e01ba006c01f14c2002400e8a7514e6473443287d714ca180c0338a632112219c26c85210e5e115c29580cb001a0eb453683a9074a218c409879d0fd61a6c44c88950c12023483586d90286161410d923f0ac2440410481df03ca06140e78a40811b29cc35b8a4880cf013c033914114cd019e0468008809f002401bca7709f229a2006c01f14c2002400e8a7514e6473443187eb0a421cbc532869b090a11c45344009801a29b40048a73006e16142c48a6f009e29dc48a8a6723ea06fa027c00d14da002453980370b1201ba01bc01d14ea00345368a65003e21ac5304009803e2984532800d14da0eb4535801d14ea1a6c027804314ce11bc00485851b9605046b684b9104204f43f784891352041401b4009803a29d4535804f00ce298c0258659064e0022033ca6b009e010c53380670a2a29da033d3b3009f007c5308a65001a29b400e8a7514e2013c5868a62809f013c51f8a710c3a007c5308a65001a29b41d6801d14ea1a6c44c8895129629dc6c7843710d62964432886310ba16142ca859714be1f5c40e87eb039647d420f8a6708de1aec87684890d32435c25f81d501d60b041be82b0809f007c5308a65001a29b400e8a75009e29043fc8a32809f007c5308a65001a29b400e8a750d36013c53183ff146626a418b8b46809f00345368a65003a29d400f8a61129629dc0278a7110d6161452f91f51222299a027ca6b129628cc0278297053208b40058532809f003400f801d14ea19642c280c902810036534800d1466013c11b823314a628fc1c48066809f003400f8a61003a29d4532804f06e6019c51f8d8f003e298400e8a750c062194311911d14dd019e00e8a75003e2984532863b278a29cc3f1801f14c2100453293e102b620042b5404f801a007c5308401003a29d4532804f00ce363c42e873927c2056c4004067801a28cc00f8a6114ca007453a8a3f00ce0d7c1048d8f147e003400f8a61003a29d43018865103a188c53786cb21ee0a4c3c58a7080cf007c530801d14ea180c532871110ca188c53786cb0c6643dc0ed8a70809f28cc00e8a7514ca1a6c007ca53001e0ab4524400d94ee003451f8627003e2984200801d135213c41ac850f14c6007c530801d14ea299438888650f1e26a430186f714660254119948d105e29c440d8d2a801b29dc00f801d04ba26a427880670e0629241ac86bd14ca11c400f8a61003a29d4301869b0dee226444a850b01621c442878a6702b6058c0b0886510c621748e88a63009e445c15783a70e6200343a887d1015e1e1c69c8eb70efe210c1e88a41054e29bc10484a91bbe0bf473c4067803a16b4532801d14ea29dc00f8a610c06143c531871110c6219434d850b14ce02c420084710dee294c0338a6f07a21dcc19e40678a76187c35c831b105d007600f8a6114ca026453580d1014a204400e8a6d1ada161445b8a73138645a45388a6f0c164ae200ec06704be29944d4809914d6034403380d514e61a540528a6908e2007440587750fd6007c5308a410212121c25c85330376425c1a78191146503564aa84cd04be14cc009c1550025019e00e87390d56183c068809914d6007c53289a914a629a4238806714e6255426686c90aba1c1c95986e3148100764d4801f14c2299400e8a53284229a200eca69003e29844d48a33012a1aac05287eb14ca11c4a02815b242229040848137074a28a400e80210146046470440a581aa029453640d58faa26a400f8a6114ca0eb4534849114650296402878d01a226a400f8a6114ca29a423887b9280a294c0ad92111482029495b914d14e228fca558a32814b29944d4801f14c229a423888050f72294c04c8a6b280a056c9088a41021203443ea877114ee143c531830f212e0d3c51980950922064470483a50376206c8ef80a522b6248411f40d181a229a453382a50a120912068ca690df6299c0688a730d6a299434a846f054a14243658a6314de2924991853b091e0dcc52990fd0d3a1a14520896f05521e92068c09914d6034429983c30549034604c8a6b003e29844d480ed016e14b453883fd0549026600f8a611352148427580ec803f007c068809901aa450453140d594d2007c27b8a6a81a329a400f8a6b09ea299a04cca69076e29da046c4f514d1007e06a80d114ee02645328a49003e294c2e0848f14e5007e8ce8a6f0d82298c310853b14ea1a6c37b90fd147e1a1400f8a710bee0234362850314d226a423884030efe290410486e90b0a07dc519408d94ea15b4539401f8e02183400f81810c5a4adc9eb896f063e0234938828481ab034453b870114ca252c5398a49091e294c1ba80d114ee43f4538829d033d0346532809914ea1a6c534850b14ce034430880d50e06143c531885307e229bc51f837514e20e0c6e140d58a16299c2a0872114ea1a6c4298a6f01aa29c40a28dc281ab1c8400f833c81a3026453a8a6914da143c531850b14ce214c537861f080a4694432911701aa0d3c9e78a7114be03441fc863d157903560038a33013229d4064c3631351026653286ff2706139c06a8a6d01b629c48c386250cde19d410480991482) (ReplayFast.packedGroup 6 0x30040c68bd480a7004c25c807b00964ed40098011180e316c61583ad08e21a7c15e848502b605943f6921115b21f5c248404b93e61abc009c0110026312402585330972014c621860b001a0a9428d8c0d125e0c0419787a080a730746228c3f0d62003440b851b17f2045c606404b809614b44f2806300fa10c4043404b80263114624800d0022012c61f8bcf27e2014c5fc861309ce0184071405395d2279460e869d21322d52025c9e500960dcc0088c3f15d21e7c11b907d0f6e446c43985550a36310c60693cf183a20a45fc404b80260044025949918920034622831f0fb22d5458483811f864ab4032404b866e004e0089383010a48849f88013077e1a740b8838f189200345fc837f12020e344f24013810a4e0c008804b183a2794009805312aa0b8a025c04b1839021629984cd238e021434e838f02e2030c53440858a6613344f28c1d2706004402582e300a733e45bd8c7d21322c42025ca4310a226a201ec15511f2024a008c0850c1e004432d803d00f62f3a01ed18100a6012c008860f0cb61a048c080530096183c4fa809d007a004432d8336813b4604029804b0022183c32d84e70cd102168c0805300960044307865b09ce2f748c0801113ea014c025860f0cb60214307865b07690216624803d17b5014e04289f5212e0044307865b069e46042738053013a301c624811517b50276634805380a600441b0807b0c32425c307865b069e1e5c5e74053813a2c3c0088b11212e183c32d8add13ea0d3c02980e515a9027657b8af10022183c32d8ad913ea059484b834f01ca2b42042c9f5212e0044307865b069e46042738bf5183a021404e8b0516062b6c0b280e515a5027630780110cb62f2c30791810022196c4fa84e717ea307404286ab09620274615861f0c32197466a409d93ea460460e84e717ea12c430780110cb60214615861903f502165728bcb007b095c258828d0c2a195a008c03d0022021204bc01312a900f64d48011a302139c30786ab0642028c84b8367061e1a84008823b0a5a004c0128131029200f203dc5130019012e2d580b7009501de409879d0e764fac04f4061a67621b403e403d8a42000463d8979111221dc0e080cd0076085c24983eb0da21bb43fd86c7029500461b286ff280200f49b193f101c2004c9f284130392079c983860b00c20e6c04b871321fa00440e08043132607bc330883f07ad0046070930726c64fc40f3839b27ca104c3188651004a05242d78013280243848dd86a1081e027442c827b010212bc03b807b174206dc0f880e700221d0a03dc3e300f50276318909b051605341e64097a8fa04aa01ed40106ca00f4275875d048500f61b2830f001a0284305827128020d9437f946d04761c4c29993c123760d0435085a9016e517c9d590d3034a2164886939304f618a44c18e2d1dca3e447ca803d04ba3e9c04e810705ee083404b40a1a8020d9437f829d0b6e08f40578715017e028429080a5061e14cc11d862928be46ec1e490d3001a16a40d285110a1a443413d8e2d019e3eba050c0bf06ca16dc14e86ff001a50040648113028e028441f876a819308ec8dd90d321fa13ec15c81a5057638b205fc365280216dc37f829d017e08ec9e093ab16aa2ba45fc80951c5a38bc06480a50701032600681bd187902fe0898147014220fc058c76b001902bea3681130a6d029630791810d56196c18784e70d4205a204dc3bb1266182c0a94099a7e24d8c2de408f8d3a151404789bf15ca2b640b2811525620d3c05f408fa33a1a7404789d7077a35345e58bd3164608d429d8bd12952026a047c49d0c2e12c40f1404f86b6013a046c54d036e0694798406f80b649ac29940678216000201ac63d00690116033804500de0acc499834b0cb24c7c17588cb269501be02282b30cb21c0c03786db0dce0a1a037c04512660acc1a5806f011e082438186c90bc20234385408f808a01bc8f585330cae18349d9816c80df0114499889721710116022806f05661c0c047834b0bce12dc420853d03fa0ba2047c045263e019a037c045056601bc033931f069616bc63892b70691011615982eb00de01148b7808f1e0a0c92047d3b3008b0acc17782eb00de01141a585e7047a14f4782808e808b0acc17782eb00de011485c91cb1e0a179c29e808f90820c92022c0450a660acc175917912a61174047404581320acc175917900de05649a58045059a0e4a04cc2b305d601bc8f5806702b213fc29881390649023e0c98a6a811b0acc381816f278e0bcc450808e80df08ac46240678a661174a0d404f86da001a01bc28f0cb1007e27d800d801e00340048a6909f24ecc53b400f8012007453a801f14c229940338037001a2994004800f0976299c36484b90d4e468201bc00d14ca002400784bb14ce1b2425c801d14ea29c46298865103a007c5308a6f1192161433e8a5e801f002401b8009001e26bc531400f94ca007453a800914e2314c43384d9003e2984231800f223a18cc29588650fae180c1e2804f00cf29b44458a68809f0dcc319801f14c2002400e8a6514ea314c43287d7103a172c43187eb001a1a6c35385a327f2158c8fa818725ca28cc53382db05a60afc57d925f22de05f42048a52801f00343628a65003a29d40048a7118a6219440e801f14c21a6c537861710e2013c531930106e6))) (q (q (ReplayFast.packedGroup 6 0x252c6c9921d05462a2c034ccb30a1a32a2032cf25036a3a0a031c23d0115002e005887a80c3002c21c405f8016094a02cc00b06d9014e0058a8e809f002c60b404b801630e2024c00b18cd00ce00584f0802300448ce91410d9a4fc4019947300d237348dc4033a7e234f4a394011802200568a092b702d5004600892b7229a055c005901701550046296815710be17942eb8665002a133429684cb10be179c8a6838b069e17dc8ce91410d9a00cc0ad926b27724cf41a189410d5a0044461831f17f2200c041905d104a20dc5ae8b650ad22d8a019c34f06960acc18f8199203d00562969141229a487400a8033067600347c681af1d8100ce95b803304ca002c0199141229a0d3c1b9804917ae309c6358c15188a2cdc34d88c08093002c01984b9233a111449a8294807b002c1b8401f8016013a009c4ed0017002c04280128017004c2e6800b039205c4047838d00160034a0d91c9011d004e03280130d4a002c04781c9007a012c8ed9151229e0a742eb871906ce0cec00089070ffa057c4bd4013803e002ca0d804b003a004c01e90fd00a500f6005860b009218b4a0d805921ee071426e866f067251fc01e84670d6500f601e86d10016023c024805923d613740e284ef03920c7c37980b312dd016602c8049256e002ca0d805f09ee13d4605405f80924adc005941b098630b202cc00b011e0124a0d81c902e201d440d800d071a06f4709808f00924adc005941b0a0213ec43c40498092003428380608097012c0064049904e00f6024805f18da0124305803d23d61bfc3168063013617c40058c4d011e07240b8805908a60682031c00b00924adc15040498dfe023c03180490c5a01fc1e1803d0d8a043c902827d0412182c39485cf0475018e0368069007a4814889860b001613ac048806300e2021c86080971c32196420e864700fa1662043c00b240a024422e4071801601b402f8c5080db01a4902803d0412182c04786ff0c5a0f0c36287290b9e177c14885f104750126024803c80bf00f4390805f009301c4024806900da023c902836502e2002c0e4860b0dfe18bc70c82cd0be20e4405c817a8093264c90291130412182c00586ff00e224f41418049008e13aa02fc00b10ea313201ec00d010e00f402f93b316b9021e2898086812f43041dd91c4811f27944d4800b09f6279a043c03d16a9019e14e8066810b002c275810280fb1bfc35286c90ae101c6005823880cb002c01e8b5680c70b440f740618016506a02fc03d16c1014e14e8d050001012e27d8507189100f601e800b001a012c28394948097002c1d7403d809600f42e0404b8026007e0058c4d003e311201ec00b001a004c01e93b3188a13ec626403d8016003401e8c4b007f13ec621403d8016003400986ff007a31344f381f9185e30f435286c50f52057c22f91db15d6160c14e8b9f06ba047c79c91bb1e3d00f60068013007a13ec00581c9001a1bfc6068c4505ea450435286c50f52117c14e90d502223c9a01ec5050019004e005941b007a004c492403d9352004e00686d1057e0c7c2808505037a1b4415f8013007a05e48a080b4807b002c0e48f9e80270b844134011863e212480f400b8022002c009894b0305004e0058011002645040c140138016004c8ce84e7002200f4038803f27e214cc25c93bf00a2017c50389fb142628740b98948807f00f4038806d001618b494c83fb038e14ca01ec00b007a18e4991803f01ee03a201fc03d0016239433780130c724674273801126e22c748ad8173007e1a744d4817113c6012c29683ca809714cc62380ba807f0c7c5129020807b00440c140138a5e004c8c3866f001614c41e1918102ae23b439380dd27fe34f425583f71a8a137a009d181002214c4297945f0206324409a4011807a0044305800b0c5a0cb435992b7061e13749d9919d038a03dc8dd8013063e0d9c87e8657082606642be403d8022182c005862d256e47ac26e93b3233a03dc00988690a8a14440064013925e1ed484d40118022310c01e80110026151201ec011001643f40924011801646740089383276a461c38e84e7061e19bc355812b0e5616d48dd803d113606a201ecf8d20ce057c232401180164674008803f002605c401e914d00a214cc9f2809901a6239a01ec00b007a00fc00981a3053a00040478120807f0044005826512960d143ca403d802200761b3832b000d0046005919d21fa1a7414e830f003a183c35586a10642028c008840704760264230401180160074355869d0c1e0c8405186a1061e43f414e801103521a8c084803d007e048201ececf1bfe057c08e809514f9007600590fd0d3a0c3c14e8011233a007401e8b71000200fe005869d03522e9487e8471233a1bec4bd815f0a1a1444a04810b100a4504426403d80160a7420385b5000236440848d04803b002c87e803e802309c4612800b0022004c5fa808f00390046008801d984e004e203800a802300441b3909680231b440058171233a16d4668868d1f1d002e009800b0a260072005cafd0026002c0068197012e2482005c013001a0d5c0308011276a012c02985330d3a0e340b8800b0079018600893b50096014c29980130d3a0e340b8803d0c16003470c813a807b00349b193f10376082437f93e500c2239c2df838f007a170c0e380d90009018663491ef15e2) (ReplayFast.packedGroup 6 0x157c03b802f009d0006006801b035606bc73d8099001a006c0d581af1cf6018c04b80110046018c0a481c701824fc49b18289202e051c04b80090a5a006c00681b1035606bc00e80031d5a040475f8e67000237dc15f805707d600ac09f802d1d4e1d6c10b90fe8013018c006801b035606bc04a809700aa0024096852f099a00a400e4009800a006c04b802100a214ba002c005001a006c0d581af00c6002480b81491cf50026002801b001a06c40d78ead00c64fc49b1802500320014006801b035606bc1c780091cf500668ce8082800b0094031936327e2025c00c8005233a48940414019801a006c04b803300c603640e38157007212bc04a9291006201e46d49363036206ac2908f4d1d9648940bf8f530102157c00c827b079e02147a740338042006a012c01b012e01ac0218020803b00749b18fa1007a018473892851d3a051c01281eb1cca01b44e54021801a0c441718d98801300e49b18149202e487c8dc8393004203ec07e823d00120d2c10086cf00b1006e0318097001a00ec00d8011243e019200dc03b001a006c032802380c6025404b8149243e170c2668043041201cc2978033004a214c2af401b8076018c9b18095001a470404d81470292487c8dc90170046006c07d80fd1d063dcc01f81b900163e0405682ed00820e3c19c85750d9e022c02e409b80760194006403b80c64d8c94880d9007236a441a81c70262055c023800d01360274912803a813b0034792809b1ee60bec1c9827f1ecd015604b806301b2071c0ab852e80773e2c0008f251c3e3dcc7c48ed9092600ec49c821700a9011e023801e813723847c04099a43e018a01fcf89007e000204acce500c6003404a81b1035e06ac6a980391a690256031800d1ace06dc0dc8d4f007234c2031c00d00c61c0c380838f01fd018e04b8533001a018c3b5802900e1018e04b853300c6007400680290c0d018e04d8097012a14cc0148099094a00f4031834a8137025404b91c70a65025e009809b012e07240a38df88137279c492800c813319dc062409783920256303800c80c7179c2f7844d00c5024e47381ab1be102463d39017029e20c2047c24b2522064a03fcdf1036e035c024403f91c60122012c149004900560ab802480171f6401f896f034e1f64005800f0029002e424800b136e01fc44f400986060022007c63f001d01ce31f807280a7014c004408b8c7e026202ec05d0011021e09e8008808b0114004404380860022042c1ad0011020e4be8008810324cc004407d8c7e4f4a03ac41d001101ae9d9800880d34aec00440679c320022027c63f0b79013631880088097182400440498cb20022023c00f008e43da01fc1790a1a25ba007d0fd00d20124025800d001e011c288850d168200fc59f404b801e2cba024c00f165e003c27b8b28807f012c0088075007d003e007800d1296097414e8009024a00042888b7e801f0134024825d00d20024033800f0002160c27e8b7e809b01243818047009e0824097800d11ca0024028825d009a01f4000806b0a22029c0888e7a80d72b8c004404f801a011c47280090092014412e804d063e01ac0058ea7014e013a035c29f00d501f60048051280e14ca024c25d008e45040248011007e003403ac0750c0e45b40c94075894201bc2f4831f031204a2024c04903f207240098fb5037a0032024c1f9228226a428289de807f0124002400f80ea1aa2004c00f007e020403e83ab00110206040807d19c6007c004806910450206004850d00fa30d203fc1670ba60d5415585c70b8a0ccc3dd93e080fb002403e8c430a2631a203ec00922820574609406d858e3a3a008c011000900de03681c9099a0c7c1048157099648b44558195006e031c296801f0e060acc33d85811ac6099c62e406d8856072437384d50a5a01b40ca86591ac61eaa036c1c90dce13540ca86590a5a01b201bc659006e031a03bc0d9024d01ce35382090a66024c9b193f1063a215a02cc0590bd200f2035c03d000d01a602388e480a719640788656809700142668048805308240624005a2961374025800528de4c8c014404b8096011c395404b800a51bc991804b15161424550404ba64651bc0028069000a2cd4991946f000a029c3a3837b02ce3ab48b68f808053012c5574005801a51bc0289323009a4474a3785330e56476c002802902ee0f6ca0380f5107a08141358542809b4874299404b902a338a024c0110a65011e3668075009614cc028807300921b2c03a86cd00961c040268047006614c2026c02900ea1b3402580730a66471c1c486cb0d8a2ccc026806b063e002c737828500a501ae01486cd00ea012c29991c7008a0cec058404d87ca02f4035818e8097012c01483890e4a1b2c362936327e2104c4ad404b801a00a41c4804b0a1a0492014d0fd0d9a07a425a800d264645b44488029060a1b2c26e9363280e080c0008081009a2c7a014c1e926461b1436690fd096a45b400688910856404c75381b31e8d0016014921f000901d6a0d804b0a020032025c6cd009643f4596404b80961b3457386050d8a30dc34886cb18662e6c337825d0466019c03a834f22ca2194431878f222e1ec49e18585186218249b6807703be2d4c12c818117ee02544f140758d9a012c573800706c6278a025c6cd009501c601e8061000d01b602886c522a2)) (q (ReplayFast.packedGroup 4 0x64176400d800a000c0408011003e00540f7803d068d000e006800100b6000c00f800500920044005800105660bb40098019a7821b52009c013000a011c02580670cc1004e006800503920044005800100b6007c021824100060acc1768053009a006a008c037000a07249b180872381002e9dc8000800f007c002800100160cec003400b800200342d4808d011203e40b74003807a0c7c00580610005003e4e2829a800b003c002800d000243849e080f3004e02249dc8192801f051c002c01f00260014006800100de003c19d808e801f004c000806f001a0234002c071002600049e0805b27e24d8c00680110a5a003c381820905660064002833b072620c4356809105de24dc0c581ed0dba168c2a98687006a0e8417f401985660824000805b001a1c0c96d80d9106a022411e883105da1a1c8dd807d27ce15d400c4011802614c4008805b0001004600985310a5e00340ab801f00024d8c9f8928d056e004437c40138392004c091401ba5b6001200cc07f0091005e4f2807b008e27ca003c007008a0182008c33b000900264e288cb0091001600b8ead036a3d32001d00b036e3cfa000c00d00c6006c0d581b1000200e47a6801b001a06ac0319363000a025c0048001252200e46d480d9038e00c44ba852d27e2489402380930042) (ReplayFast.packedGroup 2 0x5c003801f0002000c19d801102ea01c2001c1c9003e0004005801100e220c41a0800505660024176800301c2003c104901702ae0014026801f0e0609040f6804b00d243942bd828b0152017a001c0110016007c00080050092000c03a800d0566))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26662 : (runProg 6 (evenMask 217) (s26662,get4 s26662 0) p26662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h78 h79 h86 h91 h96 h104 h106 h109 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26662 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R (R (R Z7677 u64 64) u104 104) u128 128),(R u1 Z9 1)⟩,⟨(R Z967 u91 91),(R Z4852 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1879 53),(R (R Z5594 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2760 53),Z6737,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3988 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1176,(R (R Z5002 u79 79) u106 106),Z1176,Z1176⟩,⟨Z2151,Z5692,Z2151,Z2151⟩,⟨(R u121 Z2939 121),Z6923,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4422 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1363,(R Z5147 u86 86),Z1363,Z1363⟩,⟨(R u47 Z2408 47),Z5839,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7127 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z658,(R Z4646 u109 109),Z658,Z658⟩,⟨Z1570,Z5404,Z1570,Z1570⟩,⟨Z2663,(R (R Z6346 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3489,(R (R Z7369 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,(R (R Z7732 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R Z4892 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1955,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1955,Z1955⟩,⟨(R u53 Z2818 53),Z6780,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4134 u86 86),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5025 u79 79),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2219,(R Z5717 u109 109),Z2219,Z2219⟩,⟨(R u57 Z2955 57),Z6985,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z514,(R (R Z4453 u32 32) u96 96),Z514,Z514⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5211 u91 91),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2454,Z5966,Z2454,Z2454⟩,⟨Z3211,Z7179,Z3211,Z3211⟩⟩,⟨⟨Z713,Z4727,Z713,Z713⟩,⟨(R u65 Z1700 65),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2693,(R (R Z6490 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3569,(R Z7449 u46 46),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3835,(R Z7797 u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u47 Z1985 47),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨Z2865,Z6831,Z2865,Z2865⟩⟩,⟨⟨Z334,Z4238,Z334,Z334⟩,⟨Z1296,(R Z5048 u79 79),Z1296,Z1296⟩,⟨Z2254,Z5741,Z2254,Z2254⟩,⟨(R u57 Z3014 57),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4502,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1481,Z5261,Z1481,Z1481⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6110,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3353,(R Z7242 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z780,(R (R Z4756 u78 78) u86 86),Z780,Z780⟩,⟨Z1765,(R Z5498 u91 91),Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R (R Z6568 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3633,(R (R Z7511 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3875,(R Z7844 u46 46),(R u68 Z164 68)⟩,⟨Z1132,(R (R (R Z4979 u32 32) u79 79) u96 96),Z1132,Z1132⟩,⟨Z2042,(R (R Z5645 u32 32) u96 96),Z2042,Z2042⟩,⟨(R u57 Z2920 57),Z6886,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1329,(R (R (R Z5115 u32 32) u86 86) u96 96),Z1329,Z1329⟩,⟨Z2293,(R Z5789 u109 109),Z2293,Z2293⟩,⟨Z3092,(R Z7076 u104 104),Z3092,Z3092⟩⟩,⟨⟨Z606,(R Z4586 u106 106),Z606,Z606⟩,⟨Z1519,(R (R Z5351 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2609,Z6238,Z2609,Z2609⟩,⟨Z3424,(R Z7301 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z882,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z882,Z882⟩,⟨(R u4 Z1825 4),Z5538,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3691,Z7610,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R (R Z7687 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R (R Z4868 u78 78) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2780 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4002 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1180,(R Z5007 u79 79),Z1180,Z1180⟩,⟨(R Z2161 u46 46),Z5698,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2943 121),Z6936,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z459,(R (R (R Z4430 u32 32) u96 96) u106 106),Z459,Z459⟩,⟨Z1398,(R Z5159 u86 86),Z1398,Z1398⟩,⟨(R u47 Z2412 47),Z5854,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R Z3180 u64 64),(R (R Z7144 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z666,Z4676,Z666,Z666⟩,⟨Z1594,Z5409,Z1594,Z1594⟩,⟨Z2668,Z6362,Z2668,Z2668⟩,⟨Z3505,(R (R (R Z7387 u64 64) u104 104) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3789,(R Z7748 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4898 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1968,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1968,Z1968⟩,⟨(R u53 Z2822 53),(R Z6787 u104 104),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z302,(R Z4166 u86 86),Z302,Z302⟩,⟨(R u57 Z1239 57),(R (R Z5029 u79 79) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,Z5721,Z2230,Z2230⟩,⟨(R u121 Z2976 121),(R Z6995 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4459 u32 32) u96 96),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1447,(R (R Z5236 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2472,Z5990,Z2472,Z2472⟩,⟨(R Z3259 u128 128),Z7191,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z717,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),Z717,Z717⟩,⟨Z1723,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1723,Z1723⟩,⟨Z2699,Z6494,Z2699,Z2699⟩,⟨Z3577,(R Z7462 u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3841,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u4 Z144 4)⟩,⟨Z1082,(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),Z1082,Z1082⟩,⟨Z2016,(R (R (R Z5631 u32 32) u96 96) u109 109),Z2016,Z2016⟩,⟨(R Z2881 u64 64),(R Z6844 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4262 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1305,(R Z5061 u86 86),Z1305,Z1305⟩,⟨Z2268,(R (R Z5753 u106 106) u109 109),Z2268,Z2268⟩,⟨(R u121 Z3028 121),Z7044,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4520,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1496,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1496,Z1496⟩,⟨Z2576,Z6130,Z2576,Z2576⟩,⟨Z3373,(R Z7251 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z4771 u32 32) u78 78) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1789,(R (R Z5510 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u53 Z2726 53),Z6623,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3642,(R (R (R Z7556 u64 64) u104 104) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3879,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1141,(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),Z1141,Z1141⟩,⟨Z2052,(R (R Z5649 u32 32) u96 96),Z2052,Z2052⟩,⟨(R u57 Z2927 57),Z6901,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4354 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1336,(R (R (R (R Z5119 u32 32) u86 86) u96 96) u109 109),Z1336,Z1336⟩,⟨(R (R Z2395 u106 106) u109 109),Z5801,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R Z3099 u128 128),Z7087,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z620,Z4600,Z620,Z620⟩,⟨(R (R Z1548 u86 86) u96 96),Z5362,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2623,(R Z6278 u46 46),Z2623,Z2623⟩,⟨Z3430,Z7332,Z3430,Z3430⟩⟩,⟨⟨Z905,(R (R (R Z4832 u32 32) u78 78) u96 96),Z905,Z905⟩,⟨(R u4 Z1834 4),Z5558,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3708,Z7641,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R (R Z7696 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R (R Z4877 u78 78) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1924,(R (R Z5602 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u117 Z2785 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4038 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1189,(R Z5011 u79 79),Z1189,Z1189⟩,⟨(R u47 Z2194 47),Z5706,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2947 57),(R (R Z6958 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z466,(R (R (R Z4438 u32 32) u96 96) u109 109),Z466,Z466⟩,⟨(R Z1415 u32 32),(R (R Z5171 u86 86) u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u47 Z2416 47),Z5862,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R (R Z7162 u64 64) u104 104) u128 128),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R Z678 u46 46),Z4690,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R (R Z5418 u32 32) u91 91) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2675,Z6410,Z2675,Z2675⟩,⟨Z3534,(R (R Z7410 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3809,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1018,(R (R Z4907 u79 79) u86 86),Z1018,Z1018⟩,⟨(R Z1972 u104 104),(R (R Z5619 u32 32) u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2836 117),Z6806,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z311,Z4190,Z311,Z311⟩,⟨Z1256,(R (R Z5033 u79 79) u109 109),Z1256,Z1256⟩,⟨(R Z2238 u111 111),(R Z5726 u109 109),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3000 57),(R Z7010 u104 104),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z546,(R (R Z4465 u32 32) u96 96),Z546,Z546⟩,⟨Z1471,(R (R Z5240 u32 32) u96 96),Z1471,Z1471⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6040,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3321,(R (R Z7201 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u47 Z721 47),(R (R Z4742 u78 78) u79 79),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1735,(R Z5455 u91 91),Z1735,Z1735⟩,⟨Z2709,(R (R Z6532 u64 64) u128 128),Z2709,Z2709⟩,⟨Z3589,(R (R (R Z7478 u64 64) u104 104) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3860,(R (R Z7819 u46 46) u104 104),(R u4 Z156 4)⟩,⟨Z1093,(R (R Z4965 u79 79) u91 91),Z1093,Z1093⟩,⟨(R Z2026 u104 104),(R (R Z5637 u32 32) u96 96),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z6857 u104 104),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z4290,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1315,(R (R (R (R Z5089 u32 32) u86 86) u91 91) u96 96),Z1315,Z1315⟩,⟨Z2276,(R Z5774 u106 106),Z2276,Z2276⟩,⟨Z3052,Z7057,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z586 68),Z4550,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1505,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1505,Z1505⟩,⟨Z2598,Z6194,Z2598,Z2598⟩,⟨Z3385,(R Z7274 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z814 1),(R Z4798 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,(R (R Z5515 u32 32) u96 96),Z1808,Z1808⟩,⟨(R u53 Z2732 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3651,Z7576,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3883,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1157,(R (R (R Z4987 u32 32) u79 79) u96 96),Z1157,Z1157⟩,⟨(R u57 Z2089 57),Z5657,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2931 121),Z6907,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4369 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1340,(R (R (R Z5123 u32 32) u86 86) u96 96),Z1340,Z1340⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5821 u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R Z3103 u128 128),Z7096,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4611,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z5378 u106 106),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2645,Z6298,Z2645,Z2645⟩,⟨Z3454,Z7344,Z3454,Z3454⟩⟩,⟨⟨(R Z915 u86 86),(R (R (R Z4836 u32 32) u78 78) u96 96),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1848 68),Z5583,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),Z6718,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3718,(R Z7661 u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,Z7716,(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R Z4888 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1945 u46 46),(R (R Z5607 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2808 53),Z6769,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z250,(R (R (R Z4071 u32 32) u79 79) u96 96),Z250,Z250⟩,⟨Z1218,(R (R Z5020 u79 79) u106 106),Z1218,Z1218⟩,⟨(R u47 Z2207 47),(R Z5712 u106 106),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2951 57),(R Z6978 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4445 u32 32) u96 96),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1435,(R Z5191 u86 86),Z1435,Z1435⟩,⟨(R u47 Z2420 47),Z5871,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨(R Z3206 u128 128),(R (R (R Z7169 u46 46) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u47 Z709 47),Z4708,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u65 Z1689 65),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2680,(R (R Z6446 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3555,Z7427,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3828,(R (R (R Z7786 u64 64) u104 104) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1033 53),(R (R (R Z4913 u79 79) u86 86) u109 109),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1976 u104 104),(R (R Z5623 u32 32) u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2846 117),Z6821,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4214 u106 106),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1279 121),(R Z5042 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z5732,Z2242,Z2242⟩,⟨(R u57 Z3010 57),(R (R Z7021 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4474 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1475,(R (R Z5245 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6085 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3337,Z7228,Z3337,Z3337⟩⟩,⟨⟨(R u47 Z725 47),(R (R Z4748 u78 78) u79 79),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R Z1760 u106 106),(R (R Z5473 u91 91) u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2715,(R Z6554 u46 46),Z2715,Z2715⟩,⟨Z3595,Z7490,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3866,(R (R Z7832 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1101,(R Z4970 u79 79),Z1101,Z1101⟩,⟨Z2033,(R (R Z5641 u32 32) u96 96),Z2033,Z2033⟩,⟨(R (R Z2910 u104 104) u128 128),(R (R (R Z6873 u64 64) u104 104) u128 128),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z365 68),Z4303,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1320,(R (R (R Z5102 u32 32) u86 86) u96 96),Z1320,Z1320⟩,⟨(R Z2289 u106 106),(R Z5783 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3075 u64 64),(R (R Z7067 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4570 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1509,(R (R Z5346 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2602,(R (R Z6230 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3415,Z7295,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z843 65),(R Z4822 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1816,(R (R Z5519 u32 32) u96 96),Z1816,Z1816⟩,⟨(R u117 Z2738 117),(R (R (R Z6671 u64 64) u104 104) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3677,(R (R Z7587 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z3976 u78 78) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1163,(R Z4991 u79 79),Z1163,Z1163⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5672 u109 109),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2935 121),(R Z6913 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4398,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1347,(R Z5127 u86 86),Z1347,Z1347⟩,⟨(R u47 Z2404 47),(R Z5827 u109 109),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7109,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z653,(R Z4626 u109 109),Z653,Z653⟩,⟨Z1566,(R Z5393 u109 109),Z1566,Z1566⟩,⟨Z2658,Z6322,Z2658,Z2658⟩,⟨Z3470,Z7362,Z3470,Z3470⟩⟩,⟨⟨Z938,(R Z4843 u78 78),Z938,Z938⟩,⟨(R u68 Z1860 68),(R (R (R Z5590 u32 32) u96 96) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2756 53),Z6732,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3727,Z7671,Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R (R Z7681 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R Z968 u91 91),(R Z4855 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1885 53),(R (R Z5595 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2761 53),Z6738,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3994 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1177,(R Z5003 u79 79),Z1177,Z1177⟩,⟨Z2152,Z5693,Z2152,Z2152⟩,⟨(R u121 Z2940 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z436,(R (R Z4426 u32 32) u96 96),Z436,Z436⟩,⟨Z1364,(R (R Z5153 u86 86) u106 106),Z1364,Z1364⟩,⟨(R u47 Z2409 47),Z5842,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7131 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z660,Z4651,Z660,Z660⟩,⟨Z1571,Z5405,Z1571,Z1571⟩,⟨Z2665,(R (R Z6348 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3491,(R Z7371 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R (R Z7740 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R Z4894 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1957,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1957,Z1957⟩,⟨(R u53 Z2819 53),Z6781,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R (R Z4137 u32 32) u86 86) u96 96),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R Z1233 u96 96),(R Z5026 u79 79),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2223,Z5718,Z2223,Z2223⟩,⟨(R u57 Z2956 57),(R Z6986 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z515,(R (R Z4454 u32 32) u96 96),Z515,Z515⟩,⟨(R Z1444 u91 91),(R (R Z5222 u32 32) u96 96),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u47 Z2459 47),Z5970,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨(R Z3233 u64 64),Z7186,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u47 Z714 47),Z4732,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R u65 Z1703 65),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2694,(R (R Z6491 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3570,(R (R Z7452 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3837,(R Z7799 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4944 u79 79) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u47 Z1986 47),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨Z2869,Z6832,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z335 4),Z4242,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1299,(R Z5053 u79 79),Z1299,Z1299⟩,⟨Z2258,Z5742,Z2258,Z2258⟩,⟨(R u57 Z3015 57),(R (R Z7036 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4506,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1485,Z5263,Z1485,Z1485⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6114,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3355,Z7243,Z3355,Z3355⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4757 u78 78) u86 86),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1782,(R Z5505 u91 91),Z1782,Z1782⟩,⟨(R u53 Z2722 53),Z6594,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3635,Z7513,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3876,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1134,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1134,Z1134⟩,⟨Z2044,(R (R Z5646 u32 32) u96 96),Z2044,Z2044⟩,⟨(R u57 Z2922 57),Z6889,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4328 u91 91),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1330,(R (R (R Z5116 u32 32) u86 86) u96 96),Z1330,Z1330⟩,⟨(R Z2294 u106 106),(R Z5792 u109 109),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3093,(R Z7078 u46 46),Z3093,Z3093⟩⟩,⟨⟨Z608,(R Z4590 u109 109),Z608,Z608⟩,⟨Z1520,Z5352,Z1520,Z1520⟩,⟨Z2610,Z6246,Z2610,Z2610⟩,⟨Z3425,Z7305,Z3425,Z3425⟩⟩,⟨⟨Z885,(R (R (R Z4829 u32 32) u78 78) u96 96),Z885,Z885⟩,⟨(R u4 Z1827 4),Z5541,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2743 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3692,(R (R Z7617 u64 64) u128 128),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,Z7688,(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R Z4871 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1909 117),(R (R Z5599 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2781 117),Z6749,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4014 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1181,(R Z5008 u79 79),Z1181,Z1181⟩,⟨(R Z2162 u46 46),Z5699,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2944 121),Z6937,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z461,(R (R (R Z4432 u32 32) u96 96) u106 106),Z461,Z461⟩,⟨Z1403,(R Z5164 u86 86),Z1403,Z1403⟩,⟨(R u47 Z2413 47),Z5856,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7147,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z669,Z4682,Z669,Z669⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5412,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2671,Z6394,Z2671,Z2671⟩,⟨Z3527,(R (R Z7391 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3801,(R (R Z7753 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4900 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1969,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1969,Z1969⟩,⟨(R u117 Z2833 117),(R Z6789 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z303,(R Z4178 u86 86),Z303,Z303⟩,⟨(R u57 Z1242 57),(R (R Z5030 u79 79) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,Z5723,Z2235,Z2235⟩,⟨(R u121 Z2977 121),(R (R Z7000 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4461 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1464,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1464,Z1464⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6013 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R (R Z3260 u111 111) u128 128),Z7192,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u47 Z718 47),(R (R Z4739 u78 78) u79 79),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1726,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1726,Z1726⟩,⟨Z2703,(R Z6517 u46 46),Z2703,Z2703⟩,⟨Z3583,(R (R Z7467 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3854,Z7810,(R u4 Z145 4)⟩,⟨Z1087,(R (R Z4955 u79 79) u91 91),Z1087,Z1087⟩,⟨Z2022,(R (R Z5634 u32 32) u96 96),Z2022,Z2022⟩,⟨(R Z2883 u64 64),(R (R Z6847 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),Z4266,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1310,(R (R (R Z5075 u32 32) u86 86) u96 96),Z1310,Z1310⟩,⟨Z2273,(R Z5757 u106 106),Z2273,Z2273⟩,⟨(R u121 Z3036 121),(R (R Z7052 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4532,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1498,(R (R Z5327 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2581,(R (R Z6166 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3375,(R (R Z7256 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z4786 u32 32) u78 78) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1790,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1790,Z1790⟩,⟨(R u53 Z2728 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3644,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3880,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1146,(R (R (R Z4984 u32 32) u79 79) u96 96),Z1146,Z1146⟩,⟨Z2055,(R (R Z5650 u32 32) u96 96),Z2055,Z2055⟩,⟨(R u57 Z2928 57),Z6902,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4358 u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1337,(R (R (R Z5120 u32 32) u86 86) u96 96),Z1337,Z1337⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5806,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3100 u128 128),(R Z7091 u46 46),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z621,Z4604,Z621,Z621⟩,⟨(R (R Z1549 u78 78) u96 96),Z5368,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2634,(R (R Z6290 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3441,(R Z7337 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R Z911 u86 86),(R (R (R Z4833 u32 32) u78 78) u96 96),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1836 4),(R Z5563 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3710,(R (R Z7642 u64 64) u128 128),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R (R Z7704 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R (R Z4879 u78 78) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1928,(R (R Z5604 u32 32) u96 96),Z1928,Z1928⟩,⟨(R u117 Z2787 117),Z6764,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z225,(R Z4046 u78 78),Z225,Z225⟩,⟨Z1192,(R (R Z5012 u79 79) u106 106),Z1192,Z1192⟩,⟨(R u47 Z2196 47),Z5707,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2948 57),(R Z6965 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4440 u32 32) u96 96) u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1418,(R Z5177 u86 86),Z1418,Z1418⟩,⟨(R u47 Z2417 47),Z5865,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3203,Z7165,Z3203,Z3203⟩⟩,⟨⟨Z706,Z4692,Z706,Z706⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5430 u91 91),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2677,Z6414,Z2677,Z2677⟩,⟨Z3536,Z7411,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3823,(R (R Z7768 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R (R Z4908 u32 32) u79 79) u86 86) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1973 u104 104),(R (R Z5620 u32 32) u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2843 117),(R (R Z6817 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z317,Z4198,Z317,Z317⟩,⟨(R u121 Z1268 121),(R (R Z5035 u79 79) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,(R Z5728 u109 109),Z2239,Z2239⟩,⟨(R u57 Z3001 57),Z7014,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4466 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1472,(R (R Z5241 u32 32) u96 96),Z1472,Z1472⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6062,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3327,Z7220,Z3327,Z3327⟩⟩,⟨⟨Z722,(R (R (R Z4743 u78 78) u79 79) u109 109),Z722,Z722⟩,⟨Z1736,(R Z5463 u91 91),Z1736,Z1736⟩,⟨Z2710,Z6538,Z2710,Z2710⟩,⟨Z3591,(R (R Z7482 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3861,(R Z7821 u104 104),(R u4 Z157 4)⟩,⟨Z1097,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1097,Z1097⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z5638 u32 32) u96 96),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z2907 u128 128),Z6861,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z4291,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1316,(R (R (R Z5092 u86 86) u91 91) u106 106),Z1316,Z1316⟩,⟨Z2278,(R Z5776 u106 106),Z2278,Z2278⟩,⟨Z3072,Z7058,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z587 68),Z4552,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1506,(R (R Z5343 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2599,Z6200,Z2599,Z2599⟩,⟨Z3386,(R (R (R Z7282 u64 64) u104 104) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1813,(R (R Z5516 u32 32) u96 96),Z1813,Z1813⟩,⟨(R u53 Z2735 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3671,(R (R Z7577 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3886,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1158,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1158,Z1158⟩,⟨(R u57 Z2095 57),Z5661,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2932 121),Z6908,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4370 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1342,(R (R (R Z5124 u32 32) u86 86) u96 96),Z1342,Z1342⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5822 u109 109),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3104 u128 128),(R (R Z7106 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4612,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1553,(R Z5381 u106 106),Z1553,Z1553⟩,⟨Z2646,Z6302,Z2646,Z2646⟩,⟨Z3456,(R (R Z7352 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R Z916 u86 86),(R (R (R Z4837 u32 32) u78 78) u96 96),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1853 68),Z5586,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z6719,Z2753,Z2753⟩,⟨Z3719,(R Z7663 u46 46),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3776,(R Z7721 u104 104),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R Z4889 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1948 u46 46),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2809 53),Z6770,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z254,(R Z4080 u79 79),Z254,Z254⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5021 u79 79) u109 109),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u47 Z2208 47),(R Z5713 u106 106),(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨(R u57 Z2952 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4446 u32 32) u96 96),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1436,(R Z5192 u86 86),Z1436,Z1436⟩,⟨(R u47 Z2421 47),(R (R Z5950 u64 64) u128 128),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨(R Z3207 u128 128),(R (R Z7172 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z710,Z4714,Z710,Z710⟩,⟨(R u65 Z1692 65),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2681,(R (R Z6448 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3563,(R Z7428 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3829,(R (R Z7790 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4917 u79 79) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1977,(R (R Z5624 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2847 117),(R Z6823 u104 104),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z330,Z4218,Z330,Z330⟩,⟨(R u121 Z1280 121),(R Z5043 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,Z5736,Z2243,Z2243⟩,⟨(R u57 Z3011 57),(R (R Z7023 u46 46) u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4478,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1476,(R (R Z5246 u32 32) u96 96),Z1476,Z1476⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6098 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3341,(R Z7234 u46 46),Z3341,Z3341⟩⟩,⟨⟨Z758,(R (R Z4750 u78 78) u79 79),Z758,Z758⟩,⟨Z1761,(R Z5477 u91 91),Z1761,Z1761⟩,⟨Z2716,(R (R Z6565 u64 64) u128 128),Z2716,Z2716⟩,⟨Z3596,Z7492,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3868,(R (R (R Z7836 u64 64) u104 104) u128 128),(R u68 Z161 68)⟩,⟨Z1102,(R (R Z4971 u79 79) u109 109),Z1102,Z1102⟩,⟨Z2036,(R (R Z5642 u32 32) u96 96),Z2036,Z2036⟩,⟨(R (R Z2911 u104 104) u128 128),(R (R Z6877 u64 64) u128 128),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z366 68),Z4309,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1325,(R (R Z5105 u86 86) u106 106),Z1325,Z1325⟩,⟨(R Z2290 u106 106),(R Z5785 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3086,Z7070,Z3086,Z3086⟩⟩,⟨⟨Z599,(R Z4574 u106 106),Z599,Z599⟩,⟨Z1510,(R (R Z5348 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2606,(R (R Z6232 u64 64) u128 128),Z2606,Z2606⟩,⟨Z3417,Z7296,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z845 65),(R Z4825 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,(R (R Z5520 u32 32) u96 96),Z1817,Z1817⟩,⟨(R u117 Z2739 117),(R (R (R Z6672 u64 64) u104 104) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3684,(R (R Z7596 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z3982 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1165,(R (R Z4994 u79 79) u109 109),Z1165,Z1165⟩,⟨Z2138,(R Z5682 u109 109),Z2138,Z2138⟩,⟨(R u121 Z2936 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4406,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,(R Z5132 u86 86),Z1349,Z1349⟩,⟨(R u47 Z2405 47),(R Z5834 u109 109),(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7112 u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z654,(R Z4634 u109 109),Z654,Z654⟩,⟨Z1567,(R Z5396 u109 109),Z1567,Z1567⟩,⟨Z2659,(R Z6334 u46 46),Z2659,Z2659⟩,⟨Z3471,Z7363,Z3471,Z3471⟩⟩,⟨⟨Z940,(R Z4845 u78 78),Z940,Z940⟩,⟨(R u68 Z1864 68),(R (R Z5591 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2757 53),Z6733,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3729,(R (R Z7672 u64 64) u128 128),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R Z7683 u46 46),(R u1 Z12 1)⟩,⟨(R Z969 u91 91),(R Z4858 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1900 117),(R (R Z5596 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2762 53),(R Z6742 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1178,(R Z5005 u79 79),Z1178,Z1178⟩,⟨(R Z2157 u46 46),Z5694,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2941 121),Z6934,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z440,(R (R Z4428 u32 32) u96 96),Z440,Z440⟩,⟨Z1394,(R (R Z5156 u86 86) u106 106),Z1394,Z1394⟩,⟨(R u47 Z2410 47),Z5843,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3158,(R Z7133 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z663,Z4663,Z663,Z663⟩,⟨Z1572,Z5407,Z1572,Z1572⟩,⟨Z2666,Z6350,Z2666,Z2666⟩,⟨Z3501,Z7372,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R Z7742 u104 104),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R Z4895 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1959,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1959,Z1959⟩,⟨(R u53 Z2820 53),Z6782,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R (R Z4138 u32 32) u86 86) u96 96),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5027 u79 79),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2224,Z5719,Z2224,Z2224⟩,⟨(R u121 Z2973 121),Z6990,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z517,(R (R Z4457 u32 32) u96 96),Z517,Z517⟩,⟨(R (R Z1445 u91 91) u96 96),Z5224,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u47 Z2461 47),Z5978,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3255,(R (R Z7187 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R u47 Z715 47),(R (R (R Z4733 u78 78) u79 79) u86 86),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1712,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1712,Z1712⟩,⟨Z2697,(R (R Z6492 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3574,(R (R Z7460 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3839,Z7801,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1077,(R Z4948 u79 79),Z1077,Z1077⟩,⟨(R u47 Z1995 47),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2878,(R Z6833 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z339 4),Z4250,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1300,(R Z5055 u79 79),Z1300,Z1300⟩,⟨Z2264,Z5743,Z2264,Z2264⟩,⟨(R u121 Z3026 121),Z7038,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4510,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1487,Z5265,Z1487,Z1487⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6125,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3357,Z7246,Z3357,Z3357⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4760 u78 78) u86 86) u109 109),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1787,(R Z5508 u91 91),Z1787,Z1787⟩,⟨(R u53 Z2724 53),(R (R Z6598 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3637,(R (R Z7521 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3877,(R (R Z7848 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1135,(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),Z1135,Z1135⟩,⟨Z2046,(R (R Z5647 u32 32) u96 96),Z2046,Z2046⟩,⟨(R u57 Z2925 57),Z6891,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z387,(R (R Z4340 u91 91) u109 109),Z387,Z387⟩,⟨Z1334,(R (R (R (R Z5117 u32 32) u86 86) u96 96) u106 106),Z1334,Z1334⟩,⟨(R Z2320 u46 46),(R Z5794 u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3094,(R (R Z7081 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z609,Z4596,Z609,Z609⟩,⟨Z1533,Z5358,Z1533,Z1533⟩,⟨Z2611,Z6254,Z2611,Z2611⟩,⟨Z3427,(R (R Z7306 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨Z888,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z888,Z888⟩,⟨(R u4 Z1828 4),(R Z5547 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3696,(R (R (R Z7622 u64 64) u104 104) u128 128),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3750,(R Z7693 u46 46),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R Z4872 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1913 117),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2782 117),Z6751,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4030 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1182,(R Z5009 u79 79),Z1182,Z1182⟩,⟨Z2189,Z5702,Z2189,Z2189⟩,⟨(R u121 Z2945 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z462,(R (R Z4434 u32 32) u96 96),Z462,Z462⟩,⟨Z1404,(R (R Z5166 u86 86) u109 109),Z1404,Z1404⟩,⟨(R u47 Z2414 47),Z5859,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7150,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z676 u46 46),Z4683,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5414,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2672,(R (R Z6398 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3530,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3803,(R (R (R Z7758 u64 64) u104 104) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4902 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1970,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1970,Z1970⟩,⟨(R u117 Z2834 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z306,(R Z4186 u86 86),Z306,Z306⟩,⟨(R u57 Z1248 57),(R (R Z5031 u79 79) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2236 u111 111),Z5724,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2979 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4462 u32 32) u96 96),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1469,(R (R Z5238 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2493,(R (R Z6026 u64 64) u128 128),Z2493,Z2493⟩,⟨(R (R Z3261 u111 111) u128 128),Z7193,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z719,(R (R Z4740 u78 78) u79 79),Z719,Z719⟩,⟨Z1729,(R Z5452 u91 91),Z1729,Z1729⟩,⟨Z2706,(R Z6519 u46 46),Z2706,Z2706⟩,⟨Z3585,(R Z7468 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3858,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1088,(R (R Z4957 u79 79) u91 91),Z1088,Z1088⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5635 u32 32) u96 96),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2892,Z6851,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z346 4),(R Z4275 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1311,(R Z5084 u86 86),Z1311,Z1311⟩,⟨Z2274,(R Z5760 u106 106),Z2274,Z2274⟩,⟨(R u121 Z3037 121),Z7053,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4542,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1499,(R (R Z5340 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2582,(R (R Z6168 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3382,(R (R Z7264 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4787 u78 78),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1799,(R (R Z5512 u32 32) u96 96),Z1799,Z1799⟩,⟨(R u53 Z2729 53),(R (R Z6628 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3645,(R (R Z7566 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3881,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1151,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1151,Z1151⟩,⟨Z2056,(R (R Z5651 u32 32) u96 96),Z2056,Z2056⟩,⟨(R u57 Z2929 57),Z6904,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4366 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1338,(R (R (R Z5121 u32 32) u86 86) u96 96),Z1338,Z1338⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z5813,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R Z3101 u128 128),(R (R Z7094 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4606,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z5369,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2635,(R (R Z6292 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3443,(R Z7339 u46 46),Z3443,Z3443⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z4834 u32 32) u78 78) u96 96),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1837 4),(R Z5565 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),Z6713,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3712,(R (R Z7651 u64 64) u128 128),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R Z7712 u104 104),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R (R Z4882 u78 78) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1937,(R (R Z5605 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2806,Z6767,Z2806,Z2806⟩⟩,⟨⟨Z248,(R (R (R Z4069 u32 32) u79 79) u96 96),Z248,Z248⟩,⟨(R Z1203 u32 32),(R (R (R Z5013 u79 79) u106 106) u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2198,(R Z5708 u106 106),Z2198,Z2198⟩,⟨(R u57 Z2949 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4441 u32 32) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1419 u32 32),(R Z5186 u86 86),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u47 Z2418 47),Z5867,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3204,(R (R Z7166 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z707,Z4694,Z707,Z707⟩,⟨Z1659,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1659,Z1659⟩,⟨Z2678,Z6416,Z2678,Z2678⟩,⟨Z3540,(R (R Z7422 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3826,(R (R Z7775 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1030 53),(R (R Z4909 u79 79) u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1974 u104 104),(R (R Z5621 u32 32) u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2844 117),Z6818,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z323,(R (R Z4202 u32 32) u96 96),Z323,Z323⟩,⟨(R u121 Z1270 121),(R Z5038 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2240 u111 111),(R Z5730 u109 109),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3002 57),(R (R Z7015 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4467 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1473,(R (R Z5243 u32 32) u96 96),Z1473,Z1473⟩,⟨(R (R Z2506 u104 104) u128 128),Z6068,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3331,(R (R Z7226 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z4744 u78 78) u79 79),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1744,(R (R Z5469 u91 91) u106 106),Z1744,Z1744⟩,⟨Z2713,Z6542,Z2713,Z2713⟩,⟨Z3593,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3862,(R (R (R Z7822 u64 64) u104 104) u128 128),(R u4 Z158 4)⟩,⟨Z1098,(R Z4968 u79 79),Z1098,Z1098⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z5639 u32 32) u96 96),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z2908 u104 104),(R (R Z6862 u64 64) u128 128),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u4 Z353 4),Z4294,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1317,(R (R (R Z5094 u86 86) u91 91) u109 109),Z1317,Z1317⟩,⟨Z2285,(R Z5779 u106 106),Z2285,Z2285⟩,⟨(R Z3073 u64 64),Z7059,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4554 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1507,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1507,Z1507⟩,⟨Z2600,Z6206,Z2600,Z2600⟩,⟨Z3390,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4809 u78 78) u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1814,(R (R Z5517 u32 32) u96 96),Z1814,Z1814⟩,⟨(R u53 Z2736 53),(R (R (R Z6669 u64 64) u104 104) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3674,Z7580,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3963,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1160,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1160,Z1160⟩,⟨(R u121 Z2123 121),Z5662,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),Z6910,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4372 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1343,(R (R (R Z5125 u32 32) u86 86) u96 96),Z1343,Z1343⟩,⟨(R u47 Z2402 47),(R Z5824 u109 109),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3105,Z7107,Z3105,Z3105⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4616,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1564,Z5386,Z1564,Z1564⟩,⟨Z2648,Z6310,Z2648,Z2648⟩,⟨Z3458,(R Z7358 u46 46),Z3458,Z3458⟩⟩,⟨⟨Z917,(R Z4838 u78 78),Z917,Z917⟩,⟨(R u68 Z1854 68),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),Z6720,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3725,Z7665,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3778,(R (R (R Z7722 u64 64) u104 104) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R Z4890 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1949 u46 46),(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2810 53),(R Z6773 u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z258,(R (R Z4092 u79 79) u109 109),Z258,Z258⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z5023 u79 79),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2213,(R Z5715 u106 106),Z2213,Z2213⟩,⟨(R u57 Z2953 57),Z6982,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z493,(R (R Z4449 u32 32) u96 96),Z493,Z493⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5195 u32 32) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u47 Z2425 47),Z5958,(R u47 Z2425 47),(R u47 Z2425 47)⟩,⟨(R Z3208 u128 128),Z7173,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z711,Z4718,Z711,Z711⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2683,Z6458,Z2683,Z2683⟩,⟨Z3566,(R (R Z7433 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3830,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4920 u79 79) u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u47 Z1982 47),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2848 117),(R Z6825 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4222 u109 109),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1282 u91 91),(R Z5044 u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2245,Z5737,Z2245,Z2245⟩,⟨(R u57 Z3012 57),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4490,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1478,(R Z5258 u106 106),Z1478,Z1478⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6100 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3351,(R (R Z7237 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z762,(R (R Z4754 u78 78) u86 86),Z762,Z762⟩,⟨(R Z1762 u106 106),(R Z5480 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2717,(R (R Z6566 u64 64) u128 128),Z2717,Z2717⟩,⟨Z3613,(R (R Z7500 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3873,(R (R (R (R Z7839 u46 46) u64 64) u104 104) u128 128),(R u68 Z162 68)⟩,⟨Z1129,(R Z4976 u79 79),Z1129,Z1129⟩,⟨Z2038,(R (R Z5643 u32 32) u96 96),Z2038,Z2038⟩,⟨(R u57 Z2916 57),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4311,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1326,(R (R Z5107 u86 86) u109 109),Z1326,Z1326⟩,⟨(R Z2291 u106 106),(R Z5787 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3087,Z7071,Z3087,Z3087⟩⟩,⟨⟨Z602,(R Z4578 u106 106),Z602,Z602⟩,⟨Z1517,(R (R Z5349 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2607,Z6234,Z2607,Z2607⟩,⟨Z3420,Z7297,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z5531,Z1818,Z1818⟩,⟨(R u117 Z2740 117),Z6682,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3689,Z7597,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z3984 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1169,(R Z4998 u79 79),Z1169,Z1169⟩,⟨Z2140,(R Z5686 u109 109),Z2140,Z2140⟩,⟨(R u121 Z2937 121),Z6917,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4410,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,(R Z5142 u86 86),Z1355,Z1355⟩,⟨(R u47 Z2406 47),(R Z5837 u109 109),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7114 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z655,(R Z4638 u109 109),Z655,Z655⟩,⟨Z1568,Z5402,Z1568,Z1568⟩,⟨Z2660,Z6342,Z2660,Z2660⟩,⟨Z3472,(R Z7364 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R Z964 u91 91),(R Z4850 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1871,(R (R Z5592 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u53 Z2758 53),Z6734,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3730,(R (R Z7674 u46 46) u104 104),Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3738,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z970,(R (R Z4864 u78 78) u106 106),Z970,Z970⟩,⟨(R u117 Z1903 117),(R (R Z5597 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2763 53),(R Z6744 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1179,(R Z5006 u79 79),Z1179,Z1179⟩,⟨(R Z2159 u46 46),Z5695,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2942 121),Z6935,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z453,(R (R (R Z4429 u32 32) u96 96) u106 106),Z453,Z453⟩,⟨Z1396,(R (R Z5157 u86 86) u109 109),Z1396,Z1396⟩,⟨(R u47 Z2411 47),Z5852,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7136 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z664,Z4674,Z664,Z664⟩,⟨Z1573,Z5408,Z1573,Z1573⟩,⟨Z2667,Z6358,Z2667,Z2667⟩,⟨Z3503,Z7375,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,(R (R Z7747 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R Z4897 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1967,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1967,Z1967⟩,⟨(R u53 Z2821 53),Z6783,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z301,(R Z4154 u86 86),Z301,Z301⟩,⟨Z1235,(R Z5028 u79 79),Z1235,Z1235⟩,⟨Z2225,Z5720,Z2225,Z2225⟩,⟨(R u121 Z2974 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z518,(R (R Z4458 u32 32) u96 96),Z518,Z518⟩,⟨(R Z1446 u96 96),(R (R Z5235 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u47 Z2463 47),Z5988,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨(R (R Z3258 u111 111) u128 128),Z7190,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z716,(R (R Z4734 u78 78) u79 79),Z716,Z716⟩,⟨Z1717,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1717,Z1717⟩,⟨Z2698,Z6493,Z2698,Z2698⟩,⟨Z3575,Z7461,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3840,(R Z7806 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1079,(R Z4951 u79 79),Z1079,Z1079⟩,⟨Z2000,(R (R (R Z5630 u32 32) u96 96) u109 109),Z2000,Z2000⟩,⟨(R Z2880 u64 64),(R (R Z6838 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4261 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1302,(R Z5056 u79 79),Z1302,Z1302⟩,⟨Z2267,Z5752,Z2267,Z2267⟩,⟨(R u121 Z3027 121),Z7042,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4514 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1495,Z5281,Z1495,Z1495⟩,⟨Z2560,Z6126,Z2560,Z2560⟩,⟨Z3359,(R (R Z7247 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4767 u78 78) u86 86),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1788,(R (R Z5509 u32 32) u96 96),Z1788,Z1788⟩,⟨(R u53 Z2725 53),(R (R Z6600 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3641,(R (R Z7530 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3878,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1137,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1137,Z1137⟩,⟨Z2047,(R (R Z5648 u32 32) u96 96),Z2047,Z2047⟩,⟨(R u57 Z2926 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4346 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1335,(R (R (R Z5118 u32 32) u86 86) u96 96),Z1335,Z1335⟩,⟨Z2388,(R Z5795 u109 109),Z2388,Z2388⟩,⟨Z3098,Z7085,Z3098,Z3098⟩⟩,⟨⟨Z615,Z4599,Z615,Z615⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z5359,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2613,Z6260,Z2613,Z2613⟩,⟨Z3428,(R (R Z7331 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨Z899,(R (R (R Z4831 u32 32) u78 78) u96 96),Z899,Z899⟩,⟨(R u4 Z1831 4),Z5555,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3707,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,Z7695,(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R Z4875 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1919 u109 109),(R (R Z5601 u32 32) u96 96),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2784 117),Z6755,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4034 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1186,(R Z5010 u79 79),Z1186,Z1186⟩,⟨Z2193,Z5704,Z2193,Z2193⟩,⟨Z2946,Z6949,Z2946,Z2946⟩⟩,⟨⟨Z464,(R (R (R Z4437 u32 32) u96 96) u109 109),Z464,Z464⟩,⟨Z1409,(R (R Z5168 u86 86) u109 109),Z1409,Z1409⟩,⟨(R u47 Z2415 47),Z5861,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R Z3183 u46 46),(R (R Z7151 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z677 u46 46),Z4686,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5417,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2673,Z6402,Z2673,Z2673⟩,⟨Z3531,(R (R Z7397 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3806,(R (R Z7762 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4903 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1971 u104 104),(R (R Z5618 u32 32) u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2835 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z307,(R Z4188 u86 86),Z307,Z307⟩,⟨(R u57 Z1250 57),(R (R Z5032 u79 79) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2237 u111 111),(R Z5725 u109 109),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2981 121),Z7009,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4464 u32 32) u96 96),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1470,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1470,Z1470⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R Z6028 u64 64) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨(R Z3263 u111 111),Z7200,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u47 Z720 47),(R (R (R Z4741 u78 78) u79 79) u106 106),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1734,(R Z5453 u91 91),Z1734,Z1734⟩,⟨Z2707,(R (R Z6530 u64 64) u128 128),Z2707,Z2707⟩,⟨Z3586,(R (R Z7473 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3859,(R (R Z7817 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1090,(R (R (R Z4958 u79 79) u91 91) u109 109),Z1090,Z1090⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z5636 u32 32) u96 96),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2898,(R (R Z6855 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z347 4),Z4278,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1313,(R Z5087 u86 86),Z1313,Z1313⟩,⟨Z2275,(R (R Z5764 u106 106) u109 109),Z2275,Z2275⟩,⟨(R u121 Z3039 121),Z7056,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4543,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1500,(R (R Z5341 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2585,Z6172,Z2585,Z2585⟩,⟨Z3384,(R (R Z7271 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4794 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1802,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1802,Z1802⟩,⟨(R u53 Z2731 53),Z6634,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3647,Z7567,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3882,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1155,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1155,Z1155⟩,⟨(R u57 Z2086 57),(R (R Z5652 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2930 121),Z6906,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4368 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1339,(R (R (R Z5122 u32 32) u86 86) u96 96),Z1339,Z1339⟩,⟨(R (R Z2398 u78 78) u109 109),Z5816,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3102,Z7095,Z3102,Z3102⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4610,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1551 u78 78) u86 86),Z5372,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2639,Z6294,Z2639,Z2639⟩,⟨Z3451,(R (R Z7342 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z914,(R (R (R Z4835 u32 32) u78 78) u96 96),Z914,Z914⟩,⟨(R u4 Z1838 4),Z5575,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),Z6716,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3713,(R (R Z7659 u64 64) u128 128),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,Z7713,(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R Z4885 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1940,(R (R Z5606 u32 32) u96 96),Z1940,Z1940⟩,⟨(R u53 Z2807 53),Z6768,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z249,(R (R (R Z4070 u32 32) u79 79) u96 96),Z249,Z249⟩,⟨Z1215,(R (R Z5017 u79 79) u106 106),Z1215,Z1215⟩,⟨(R u47 Z2202 47),(R Z5711 u106 106),(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R u57 Z2950 57),(R Z6976 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4443 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1420 u32 32),(R Z5189 u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2419 47),Z5868,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨(R Z3205 u128 128),(R Z7168 u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z708,Z4702,Z708,Z708⟩,⟨(R u1 Z1663 1),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2679,(R Z6425 u104 104),Z2679,Z2679⟩,⟨Z3546,Z7424,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3827,(R (R Z7781 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4912 u79 79) u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1975,(R (R Z5622 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u117 Z2845 117),Z6819,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4206,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1271 121),(R Z5041 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2241 u111 111),(R Z5731 u109 109),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3003 57),(R Z7018 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4468 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1474,(R (R Z5244 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2507,(R Z6077 u104 104),Z2507,Z2507⟩,⟨Z3333,Z7227,Z3333,Z3333⟩⟩,⟨⟨(R u47 Z724 47),(R (R Z4746 u78 78) u79 79),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1750,(R (R Z5472 u91 91) u106 106),Z1750,Z1750⟩,⟨Z2714,(R Z6546 u104 104),Z2714,Z2714⟩,⟨Z3594,(R (R Z7488 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3863,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1100,(R (R Z4969 u79 79) u106 106),Z1100,Z1100⟩,⟨Z2032,(R (R Z5640 u32 32) u96 96),Z2032,Z2032⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R Z6868 u64 64) u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z361 68),Z4298,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1319,(R (R Z5101 u86 86) u91 91),Z1319,Z1319⟩,⟨Z2287,(R Z5780 u106 106),Z2287,Z2287⟩,⟨(R Z3074 u64 64),(R Z7062 u104 104),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4567 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1508,(R (R Z5345 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2601,Z6214,Z2601,Z2601⟩,⟨Z3413,(R (R Z7292 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,(R (R Z5518 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u117 Z2737 117),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3675,Z7586,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z3975 u78 78) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1161,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1161,Z1161⟩,⟨(R u121 Z2125 121),(R Z5671 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),(R Z6911 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4374,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1346,(R (R (R Z5126 u32 32) u86 86) u96 96),Z1346,Z1346⟩,⟨(R u47 Z2403 47),(R Z5826 u109 109),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7108,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4620,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1565,Z5389,Z1565,Z1565⟩,⟨Z2649,Z6316,Z2649,Z2649⟩,⟨Z3469,(R (R Z7361 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨Z935,(R Z4842 u78 78),Z935,Z935⟩,⟨(R u68 Z1859 68),(R (R Z5589 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2755 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3726,(R (R Z7666 u64 64) u128 128),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3780,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R Z4891 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1950 u46 46),(R (R (R Z5610 u32 32) u96 96) u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2817 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4122 u86 86),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1231 u86 86),(R Z5024 u79 79),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2217,(R Z5716 u106 106),Z2217,Z2217⟩,⟨(R u57 Z2954 57),Z6983,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z512,(R (R Z4450 u32 32) u96 96),Z512,Z512⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R (R Z5209 u32 32) u91 91) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u47 Z2426 47),Z5962,(R u47 Z2426 47),(R u47 Z2426 47)⟩,⟨Z3209,Z7176,Z3209,Z3209⟩⟩,⟨⟨(R u47 Z712 47),Z4726,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u65 Z1698 65),(R (R (R Z5436 u32 32) u91 91) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2684,(R (R Z6489 u64 64) u128 128),Z2684,Z2684⟩,⟨Z3568,(R (R Z7443 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3833,(R (R Z7796 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1984,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1984,Z1984⟩,⟨Z2859,(R (R Z6828 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z333 u79 79),Z4234,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1288,(R Z5046 u79 79),Z1288,Z1288⟩,⟨Z2246,Z5738,Z2246,Z2246⟩,⟨(R u57 Z3013 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4498,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1479,Z5259,Z1479,Z1479⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6106,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3352,Z7238,Z3352,Z3352⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R (R Z4755 u32 32) u78 78) u86 86) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1764 u106 106),(R (R Z5487 u91 91) u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2718,(R (R Z6567 u64 64) u128 128),Z2718,Z2718⟩,⟨Z3620,(R Z7508 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3874,(R (R (R Z7842 u64 64) u104 104) u128 128),(R u68 Z163 68)⟩,⟨Z1130,(R Z4978 u79 79),Z1130,Z1130⟩,⟨Z2040,(R (R Z5644 u32 32) u96 96),Z2040,Z2040⟩,⟨(R u57 Z2918 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4314 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1328,(R Z5114 u86 86),Z1328,Z1328⟩,⟨(R Z2292 u106 106),(R Z5788 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3088,Z7072,Z3088,Z3088⟩⟩,⟨⟨Z603,(R Z4579 u106 106),Z603,Z603⟩,⟨Z1518,(R (R Z5350 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2608,Z6236,Z2608,Z2608⟩,⟨Z3422,Z7298,Z3422,Z3422⟩⟩,⟨⟨Z864,(R (R (R Z4827 u32 32) u78 78) u96 96),Z864,Z864⟩,⟨(R u4 Z1822 4),Z5533,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3690,(R (R Z7604 u64 64) u128 128),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z188 1),(R Z3987 u78 78),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1172,(R Z5001 u79 79),Z1172,Z1172⟩,⟨Z2145,Z5687,Z2145,Z2145⟩,⟨(R u121 Z2938 121),Z6920,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4421 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5146 u86 86),Z1358,Z1358⟩,⟨(R u47 Z2407 47),Z5838,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7117 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z657,(R Z4644 u109 109),Z657,Z657⟩,⟨Z1569,Z5403,Z1569,Z1569⟩,⟨Z2661,(R (R Z6345 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3475,Z7365,Z3475,Z3475⟩⟩,⟨⟨Z966,(R (R Z4851 u78 78) u109 109),Z966,Z966⟩,⟨(R u53 Z1874 53),(R (R Z5593 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2759 53),Z6736,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3732,(R Z7676 u104 104),Z3732,Z3732⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26662 ok26662)
