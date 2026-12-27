import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s19098 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 5903597691702104670220) (lf 155659) (lf 155659)) (node (lf 26941055131661) (lf 1153040263674527792) (lf 26941055131661) (lf 26941055131661)) (lf 1761367) (lf 3326229)) (node (node (lf 1187857) (lf 1153024868229808142) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 1153042464845299792) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6376005665) (lf 3391835)) (node (node (lf 14563877013) (lf 8560117995003019984918) (lf 14563877013) (lf 14563877013)) (lf 105015911243935) (lf 892973) (lf 138549069316126)) (node (node (lf 11476967587) (lf 855771896439357472) (lf 11476967587) (lf 11476967587)) (lf 51132727140365) (lf 136904835801273) (lf 126455514972206))) (node (node (node (lf 598033) (lf 7010591487311040937996) (lf 598033) (lf 598033)) (node (lf 103915460010125) (lf 1153030368606601272) (lf 103915460010125) (lf 103915460010125)) (lf 14564384921) (lf 3227941)) (node (node (lf 11879456909) (lf 7674566191972782178324) (lf 11879456909) (lf 11879456909)) (lf 1396149973103820822) (lf 128108474179749) (lf 3539303)) (node (node (lf 981886983751221386) (lf 140747555454998) (lf 981886983751221386) (lf 981886983751221386)) (lf 1459221259681833026) (lf 8523735143) (lf 2064508)) (node (node (lf 810742502202319010) (lf 1153049058693939232) (lf 810742502202319010) (lf 810742502202319010)) (lf 8707854109071898132676) (lf 140754468831452) (lf 117661569302606))) (node (node (node (lf 11476770955) (lf 5682272792713718054926) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 1153042463503122492) (lf 97318524477583) (lf 97318524477583)) (lf 120960977551514) (lf 3473717)) (node (node (lf 151734215417874) (lf 1153042460818767892) (lf 151734215417874) (lf 151734215417874)) (lf 94905178124558541550600218) (lf 7047274569) (lf 3359091)) (node (node (lf 34636696870927) (lf 1153022670011826202) (lf 34636696870927) (lf 34636696870927)) (lf 117661570228418) (lf 1657384043480219696) (lf 139653278580836)) (node (node (lf 3288670247) (lf 1153024869840420902) (lf 3288670247) (lf 3288670247)) (lf 113813078204559) (lf 17249059064) (lf 138555109113976))) (node (node (node (lf 112161729912970) (lf 7010483402019495477262) (lf 112161729912970) (lf 112161729912970)) (node (lf 3288719377) (lf 8560262135479863541828) (lf 3288719377) (lf 3288719377)) (lf 6376054863) (lf 3227973)) (node (node (lf 1677910037) (lf 7674566193072293806102) (lf 1677910037) (lf 1677910037)) (lf 103916399665325) (lf 892971) (lf 3506557)) (node (node (lf 105014031999119) (lf 6789194540624220913696) (lf 105014031999119) (lf 105014031999119)) (lf 5302231115) (lf 2089191) (lf 9298185920734395400222)) (node (node (lf 12416589993) (lf 7674701315354766327856) (lf 12416589993) (lf 12416589993)) (lf 114912791199888) (lf 3195149) (lf 846767996055027750)))) (node (node (node (node (lf 548883) (lf 1152999579327774732) (lf 548883) (lf 548883)) (node (lf 33538124849165) (lf 1044931877553291312) (lf 33538124849165) (lf 33538124849165)) (lf 12617996333166656897094) (lf 3277079)) (node (node (lf 5435957263) (lf 1153030365788028942) (lf 5435957263) (lf 5435957263)) (node (lf 101716973625493) (lf 1153042465382170712) (lf 101716973625493) (lf 101716973625493)) (lf 5973352481) (lf 3539291)) (node (node (lf 1269787) (lf 1153024868766679062) (lf 1269787) (lf 1269787)) (lf 139650796044462) (lf 8389500973) (lf 1425454)) (node (node (lf 29140078338083) (lf 7674737335355692335136) (lf 29140078338083) (lf 29140078338083)) (lf 100344827939109294114947084) (lf 1007707) (lf 7600977388355065577518))) (node (node (node (lf 1188989886728962064) (lf 1153024868095590412) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 8707709976289488486564) (lf 1153035866164822072) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1794139) (lf 3162407)) (node (node (lf 14027202705) (lf 1153018271562596372) (lf 14027202705) (lf 14027202705)) (lf 11511308765289616048152) (lf 1892455) (lf 3309929)) (node (node (lf 18144022454287) (lf 6936696432321592819738) (lf 18144022454287) (lf 18144022454287)) (lf 15369609413) (lf 8523735087) (lf 126457528238156)) (node (node (lf 1026919682631073957) (lf 855774095462613028) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 8707854107422429315212) (lf 2089087) (lf 139651802185806))) (node (node (node (lf 13624270987) (lf 7010438366023221690382) (lf 13624270987) (lf 13624270987)) (node (lf 105015105872015) (lf 972881979425620030) (lf 105015105872015) (lf 105015105872015)) (lf 8389369947) (lf 3277113)) (node (node (lf 12147957909) (lf 6493947550754970746902) (lf 12147957909) (lf 12147957909)) (lf 103916399583387) (lf 8121032777) (lf 3375481)) (node (node (lf 52228882882575) (lf 936833391197290522) (lf 52228882882575) (lf 52228882882575)) (lf 1035945575865442498) (lf 811059) (lf 9371756724247253647390)) (node (node (lf 3825541157) (lf 936839988267057190) (lf 3825541157) (lf 3825541157)) (lf 8781587041621250719886) (lf 3260675) (lf 9371909873022863589454))) (node (node (node (lf 9961593097067841052682) (lf 1153009475066789902) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 97318457409704) (lf 936857580453101638) (lf 97318457409704) (lf 97318457409704)) (lf 8523603999) (lf 3211591)) (node (node (lf 2214797333) (lf 1153009475603660822) (lf 2214797333) (lf 2214797333)) (lf 103916332548268) (lf 109412288176133264657432618) (lf 3441023)) (node (node (lf 855771900802154638) (lf 792721501656055840) (lf 855771900802154638) (lf 855771900802154638)) (lf 13758980291) (lf 66527500640313) (lf 113261241024556)) (node (node (lf 3154485291) (lf 8560145030894435418160) (lf 3154485291) (lf 3154485291)) (lf 6107619411) (lf 3326221) (lf 140749300523056)))) (node (node (node (node (lf 1335435) (lf 7674566187574735667212) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 1153024871048380472) (lf 97318390292621) (lf 97318390292621)) (lf 14430036119) (lf 3244315)) (node (node (lf 3288604689) (lf 1153042460416114702) (lf 3288604689) (lf 3288604689)) (node (lf 101167217803412) (lf 140752253075548) (lf 101167217803412) (lf 101167217803412)) (lf 843875) (lf 3473761)) (node (node (lf 120407194820755) (lf 1153025968278323222) (lf 120407194820755) (lf 120407194820755)) (lf 13356277955) (lf 15906676909) (lf 112162668904506)) (node (node (lf 10773348927599102173218) (lf 1153035864554209312) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 121510062301381) (lf 14020088513050675347516) (lf 8412679166894570913844))) (node (node (node (lf 11275534480) (lf 8560226075896518934540) (lf 11275534480) (lf 11275534480)) (node (lf 8707709976289488437388) (lf 1044936275599802424) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 104576584825608357357961290) (lf 3375405)) (node (node (lf 1812111379) (lf 8560136008302017871892) (lf 1812111379) (lf 1812111379)) (lf 136351858458776) (lf 13208364209366475784230) (lf 3457387)) (node (node (lf 34636831121431) (lf 8560009910810986151962) (lf 34636831121431) (lf 34636831121431)) (lf 56630687948871) (lf 17114718415) (lf 119861129461846)) (node (node (lf 127005338443943) (lf 6789194543922755797030) (lf 127005338443943) (lf 127005338443943)) (lf 44535523106831) (lf 14093884496544365527102) (lf 138552827412566))) (node (node (node (lf 1206988890464952330) (lf 6125012664882062114830) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 8781505959783715651750) (lf 140750239809598) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 16980353243) (lf 3440955)) (node (node (lf 10256777031044749778962) (lf 7674539171474529533974) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 855787295844155546) (lf 136904835899561) (lf 3473785)) (node (node (lf 88521357615247) (lf 1153042461221421082) (lf 88521357615247) (lf 88521357615247)) (lf 7047028807) (lf 8121131109) (lf 139648580960286)) (node (node (lf 7046897705) (lf 140748629196838) (lf 7046897705) (lf 7046897705)) (lf 1712209) (lf 3383707) (lf 846753702403866636))) (node (node (node (lf 113810124955787) (lf 7674638246268285353998) (lf 113810124955787) (lf 113810124955787)) (node (lf 434227) (lf 1153042464174211142) (lf 434227) (lf 434227)) (lf 69825364451359) (lf 3342663)) (node (node (lf 5972959257) (lf 6789194535126662774806) (lf 5972959257) (lf 5972959257)) (lf 1564735) (lf 1958091) (lf 98966650126366)) (node (node (lf 88521290481808) (lf 7674674284960909033504) (lf 88521290481808) (lf 88521290481808)) (lf 14698537163) (lf 17249018089) (lf 136350985551916)) (node (node (lf 3959775243) (lf 1153030368069730352) (lf 3959775243) (lf 3959775243)) (lf 14832836757) (lf 3260687) (lf 882808887701962812)))) (node (node (node (node (lf 1597603) (lf 7010510422517748121612) (lf 1597603) (lf 1597603)) (node (lf 103915728511141) (lf 855785090578890808) (lf 103915728511141) (lf 103915728511141)) (lf 5973401625) (lf 3244321)) (node (node (lf 10805715087) (lf 6789077440436839301140) (lf 10805715087) (lf 10805715087)) (lf 4228325399) (lf 57731139018789) (lf 3457381)) (node (node (lf 837756402512576650) (lf 972859989193064470) (lf 837756402512576650) (lf 837756402512576650)) (lf 1613893) (lf 909415) (lf 1785946)) (node (node (lf 125906229436579) (lf 8560280130087163756576) (lf 125906229436579) (lf 125906229436579)) (lf 130306155323533) (lf 141304224653533) (lf 136351925076026))) (node (node (node (lf 1812062219) (lf 1044912086343991308) (lf 1812062219) (lf 1812062219)) (node (lf 26941189316623) (lf 1153029269363392572) (lf 26941189316623) (lf 26941189316623)) (lf 121510733373595) (lf 3260721)) (node (node (lf 10403111059) (lf 1153030366190682132) (lf 10403111059) (lf 10403111059)) (lf 1531963) (lf 1908841) (lf 3441009)) (node (node (lf 52231030448159) (lf 6789194537325686030362) (lf 52231030448159) (lf 52231030448159)) (lf 12027736550504854519879) (lf 1657385143260479568) (lf 126458467762266)) (node (node (lf 126455515512999) (lf 7674674288259443916838) (lf 126455515512999) (lf 126455515512999)) (lf 100949364644900102929465358) (lf 141304291885304) (lf 139652607492186))) (node (node (node (lf 112709673787531) (lf 8559982882616152113166) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781505959233624260750) (lf 7969930296323065118788) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6376087639) (lf 3350935)) (node (node (lf 117657945956498) (lf 6493974572352735019030) (lf 117657945956498) (lf 117657945956498)) (lf 33539064504365) (lf 136355080093864) (lf 3391869)) (node (node (lf 105014166282383) (lf 8560027928508030550048) (lf 105014166282383) (lf 105014166282383)) (lf 5973352521) (lf 7852564533) (lf 8412697169198452523038)) (node (node (lf 15637749927) (lf 8560118009296671146032) (lf 15637749927) (lf 15637749927)) (lf 663629) (lf 3260681) (lf 846759199962005526))) (node (node (node (lf 927828394321764490) (lf 7010591488410552565774) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 33538930286629) (lf 8560262142076933308496) (lf 33538930286629) (lf 33538930286629)) (lf 6376104017) (lf 3440975)) (node (node (lf 12416393367) (lf 7010591492808599076886) (lf 12416393367) (lf 12416393367)) (lf 69823216705583) (lf 1941613) (lf 119857371365406)) (node (node (lf 88521290481808) (lf 1153022670414479392) (lf 88521290481808) (lf 88521290481808)) (lf 8043708269824413548682) (lf 16712016057) (lf 112161863598126)) (node (node (lf 11745452195) (lf 8560226095687728234544) (lf 11745452195) (lf 11745452195)) (lf 14765719700) (lf 3195157) (lf 990895278759051324))))) (node (node (node (node (node (lf 286731) (lf 6493893502061884063756) (lf 286731) (lf 286731)) (node (lf 33538393350181) (lf 990888681353740336) (lf 33538393350181) (lf 33538393350181)) (lf 48934106587207) (lf 3162391)) (node (node (lf 1140973581) (lf 855762000834707470) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 1044949469739335760) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6241853521) (lf 3440987)) (node (node (lf 12416458905) (lf 1153022669743390742) (lf 12416458905) (lf 12416458905)) (lf 140200551866543) (lf 8389501029) (lf 139648580960286)) (node (node (lf 11476983971) (lf 1153025968949411872) (lf 11476983971) (lf 11476983971)) (lf 51132458639373) (lf 1153058409375531192) (lf 136351119769646))) (node (node (node (lf 335897) (lf 7674674273965792755724) (lf 335897) (lf 335897)) (node (lf 130304812884133) (lf 7969930289725995352120) (lf 130304812884133) (lf 130304812884133)) (lf 136903762043033) (lf 3260709)) (node (node (lf 14026940557) (lf 8560009907512451268628) (lf 14026940557) (lf 14026940557)) (lf 1396149972701069334) (lf 129757943210180) (lf 3178857)) (node (node (lf 8043618172539877081226) (lf 1153049058022850582) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1459221259950268482) (lf 7449927759) (lf 2080894)) (node (node (lf 1026915284316102818) (lf 1153018272636338212) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 8117504253868195217548) (lf 140754468831420) (lf 119860592590926))) (node (node (node (lf 13624254603) (lf 5903633721598635327502) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155279) (lf 140750105591868) (lf 105015240155279) (lf 105015240155279)) (lf 14698496154) (lf 3424567)) (node (node (lf 1243022086067363858) (lf 140747421237268) (lf 1243022086067363858) (lf 1243022086067363858)) (lf 94905178115550791936065562) (lf 8121032805) (lf 3424627)) (node (node (lf 52228882915343) (lf 846761398649716762) (lf 52228882915343) (lf 52228882915343)) (lf 126457663250626) (lf 958547) (lf 138553901154406)) (node (node (lf 3825541159) (lf 7674701309857208188966) (lf 3825541159) (lf 3825541159)) (lf 131405532684431) (lf 17249042680) (lf 8412643151291691417676))) (node (node (node (lf 112161729937549) (lf 7674566188674247294990) (lf 112161729937549) (lf 112161729937549)) (node (lf 11215841098488869093392) (lf 1153042464039993412) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8523604055) (lf 3293509)) (node (node (lf 2214797335) (lf 8117288050842128351254) (lf 2214797335) (lf 2214797335)) (lf 139100906021045) (lf 909387) (lf 3359103)) (node (node (lf 720663361889681550) (lf 7674638256163890004000) (lf 720663361889681550) (lf 720663361889681550)) (lf 6107537483) (lf 2089175) (lf 9150620975343705309214)) (node (node (lf 15637815465) (lf 7969849220534656024624) (lf 15637815465) (lf 15637815465)) (lf 114912791199888) (lf 3244301) (lf 828759095103651888)))) (node (node (node (node (lf 548899) (lf 1153002877862707212) (lf 548899) (lf 548899)) (node (lf 90673421238059478307651620) (lf 140749300285488) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14564384967) (lf 3293463)) (node (node (lf 2214731789) (lf 8117504219226196017166) (lf 2214731789) (lf 2214731789)) (node (lf 103915996881045) (lf 140751984640088) (lf 103915996881045) (lf 103915996881045)) (lf 1585318752055656528) (lf 3318163)) (node (node (lf 50031738740763) (lf 7674701301061115166742) (lf 50031738740763) (lf 50031738740763)) (lf 139650796044446) (lf 7315497005) (lf 1474612)) (node (node (lf 55528894341157) (lf 8560181050895361425440) (lf 55528894341157) (lf 55528894341157)) (lf 114912724082829) (lf 1007675) (lf 9371873826633658515502))) (node (node (node (lf 1253521) (lf 1153025967607234572) (lf 1253521) (lf 1253521)) (node (lf 8707655931444491223180) (lf 972878680890736696) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 52233044189211) (lf 3227943)) (node (node (lf 7674638256168252850316) (lf 7674674278363839266836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 136901614280857) (lf 57731273252903) (lf 3342697)) (node (node (lf 34636831121435) (lf 7010483408616565243930) (lf 34636831121435) (lf 34636831121435)) (lf 125358017388738) (lf 7449731119) (lf 136353133035596)) (node (node (lf 6912598055) (lf 8560226089090658467876) (lf 6912598055) (lf 6912598055)) (lf 8707854109071898083468) (lf 1720444884832075870) (lf 119861129461846))) (node (node (node (lf 11476885643) (lf 675618015739559950) (lf 11476885643) (lf 11476885643)) (node (lf 131404458746023) (lf 8560280146579838173246) (lf 131404458746023) (lf 131404458746023)) (lf 68725718605901) (lf 3309881)) (node (node (lf 98966248267922) (lf 6789095455934860443670) (lf 98966248267922) (lf 98966248267922)) (lf 105015911211163) (lf 8121032745) (lf 3408249)) (node (node (lf 52231030431767) (lf 1153035864151556122) (lf 52231030431767) (lf 52231030431767)) (lf 4899528773) (lf 679987) (lf 125354929586206)) (node (node (lf 7046766629) (lf 972868785286086694) (lf 7046766629) (lf 7046766629)) (lf 1071971074416656526) (lf 3293443) (lf 9371927887421373104206))) (node (node (node (lf 9961593105863934074890) (lf 6936723447322287325198) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 97318457409680) (lf 8560226107782356140102) (lf 97318457409680) (lf 97318457409680)) (lf 52232909938767) (lf 3227975)) (node (node (lf 3825410069) (lf 7674593214670058078230) (lf 3825410069) (lf 3825410069)) (lf 138551150198964) (lf 1958125) (lf 3473791)) (node (node (lf 855771350710796430) (lf 8560081971703559094304) (lf 855771350710796430) (lf 855771350710796430)) (lf 14698520779) (lf 1693419988130267224) (lf 117659287601196)) (node (node (lf 3959791659) (lf 1153025970023153712) (lf 3959791659) (lf 3959791659)) (lf 6107586627) (lf 3162383) (lf 846777891659677752)))) (node (node (node (node (lf 1597579) (lf 8560009903114404757516) (lf 1597579) (lf 1597579)) (node (lf 103915460059301) (lf 7674701319752812838968) (lf 103915460059301) (lf 103915460059301)) (lf 118761685827734) (lf 3277083)) (node (node (lf 5436088337) (lf 140747018584078) (lf 5436088337) (lf 5436088337)) (node (lf 103366241058964) (lf 1153049062720471132) (lf 103366241058964) (lf 103366241058964)) (lf 811075) (lf 3490145)) (node (node (lf 102815008776331) (lf 7674737329858134196246) (lf 102815008776331) (lf 102815008776331)) (lf 13624713411) (lf 16980484301) (lf 1671244)) (node (node (lf 10773348927599370608674) (lf 972865486751203360) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 130306155323589) (lf 14020088513050675216444) (lf 117660227125306))) (node (node (node (lf 1138699) (lf 1153035863212032012) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 140749837156408) (lf 1433647) (lf 1433647)) (lf 104576584825608357357961242) (lf 3457325)) (node (node (lf 1812127763) (lf 1153024868632461332) (lf 1812127763) (lf 1812127763)) (lf 1116994424494424216) (lf 15638257831) (lf 3285391)) (node (node (lf 52229017165847) (lf 1153009475872096282) (lf 52229017165847) (lf 52229017165847)) (lf 12027664488512367419458) (lf 17114718383) (lf 136353804124246)) (node (node (lf 127005338427555) (lf 6936768496512700645414) (lf 127005338427555) (lf 127005338427555)) (lf 52232238784527) (lf 17249067199) (lf 139652339056726))) (node (node (node (lf 1207006482650996746) (lf 6493947546356924235790) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 8781442908838841073806) (lf 1153049060707205182) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 139103053766861) (lf 3473723)) (node (node (lf 118208171532435) (lf 8117261029244364079126) (lf 118208171532435) (lf 118208171532435)) (lf 103366643761306) (lf 136355080093924) (lf 3187075)) (node (node (lf 105014166282395) (lf 140747823890458) (lf 105014166282395) (lf 105014166282395)) (lf 5436416069) (lf 8121131061) (lf 7600977379558972555294)) (node (node (lf 11342766245) (lf 1153049059096592422) (lf 11342766245) (lf 11342766245)) (lf 5436465229) (lf 3178761) (lf 846754801915494414))) (node (node (node (lf 113811198697611) (lf 792711606051405838) (lf 113811198697611) (lf 113811198697611)) (node (lf 3959857203) (lf 140750776680518) (lf 3959857203) (lf 3959857203)) (lf 69825364418639) (lf 3391821)) (node (node (lf 5973155865) (lf 7674638250666331865110) (lf 5973155865) (lf 5973155865)) (lf 4228341807) (lf 1958059) (lf 1294366)) (node (node (lf 88521290481808) (lf 7969822190140798730272) (lf 88521290481808) (lf 88521290481808)) (lf 13893197963) (lf 17249018073) (lf 138550008840236)) (node (node (lf 11745468587) (lf 7969930285327948841008) (lf 11745468587) (lf 11745468587)) (lf 14564237461) (lf 3293455) (lf 891816086956720188)))) (node (node (node (node (lf 106663500726410) (lf 1153012773467504652) (lf 106663500726410) (lf 106663500726410)) (node (lf 103915728511117) (lf 1153025970560024632) (lf 103915728511117) (lf 103915728511117)) (lf 8120901705) (lf 3277089)) (node (node (lf 11879456911) (lf 1153003977911222292) (lf 11879456911) (lf 11879456911)) (lf 3825524759) (lf 107598678076773038304280644) (lf 3359079)) (node (node (lf 981871590588432522) (lf 990874387702579222) (lf 981871590588432522) (lf 981871590588432522)) (lf 55530505150531) (lf 1040495) (lf 1867876)) (node (node (lf 99517413531813) (lf 1153042461624074272) (lf 99517413531813) (lf 99517413531813)) (lf 121509793800333) (lf 141304224653501) (lf 139650460008506))) (node (node (node (lf 2885902347) (lf 140746884366348) (lf 2885902347) (lf 2885902347)) (node (lf 34637904994319) (lf 1153030368875036732) (lf 34637904994319) (lf 34637904994319)) (lf 14765744330) (lf 3309873)) (node (node (lf 84672462880915) (lf 936830092662407188) (lf 84672462880915) (lf 84672462880915)) (lf 34638710399019) (lf 7047274597) (lf 3457393)) (node (node (lf 17044242358287) (lf 7010555466210603302938) (lf 17044242358287) (lf 17044242358287)) (lf 12027736550504854511682) (lf 1657385143260479536) (lf 138553095848026)) (node (node (lf 126455515504802) (lf 8560118003799113007142) (lf 126455515504802) (lf 126455515504802)) (lf 114912858300559) (lf 141304291885304) (lf 126459138850916))) (node (node (node (lf 94567664820362) (lf 1153006176531857422) (lf 94567664820362) (lf 94567664820362)) (node (lf 1450033) (lf 936856480941473860) (lf 1450033) (lf 1450033)) (lf 6376087631) (lf 3547567)) (node (node (lf 117658348617879) (lf 6789122477532624715798) (lf 117658348617879) (lf 117658348617879)) (lf 68723570860085) (lf 136355080077480) (lf 3416479)) (node (node (lf 87421577519247) (lf 747685505382268960) (lf 87421577519247) (lf 87421577519247)) (lf 7047094345) (lf 2089209) (lf 9371927861033094037534)) (node (node (lf 11879653541) (lf 1153022671488221232) (lf 11879653541) (lf 11879653541)) (lf 663569) (lf 3293449) (lf 846761398985261082))) (node (node (node (lf 927837190414786698) (lf 828740403070435342) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 33538930286613) (lf 1153040265822011472) (lf 33538930286613) (lf 33538930286613)) (lf 6376103969) (lf 3457359)) (node (node (lf 14563877015) (lf 7674674279463350894614) (lf 14563877015) (lf 14563877015)) (lf 69823216705567) (lf 893029) (lf 125354929586206)) (node (node (lf 10805772432) (lf 7674692299359418548256) (lf 10805772432) (lf 10805772432)) (lf 1679437) (lf 16711884985) (lf 113261375242286)) (node (node (lf 12550791339) (lf 1153035865627951152) (lf 12550791339) (lf 12550791339)) (lf 14497120404) (lf 3227925) (lf 103360737558588))))) (node (node (node (node (node (lf 548875) (lf 6936615359831718608908) (lf 548875) (lf 548875)) (node (lf 26941055082509) (lf 8560280138883256778800) (lf 26941055082509) (lf 26941055082509)) (lf 52232775720983) (lf 3211543)) (node (node (lf 2214731791) (lf 1153025967741452302) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025196665124454420) (lf 140751447769168) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 6241853473) (lf 3473755)) (node (node (lf 14563942553) (lf 7674692293861860409366) (lf 14563942553) (lf 14563942553)) (lf 140200551866527) (lf 7315693613) (lf 1409068)) (node (node (lf 93469629776035) (lf 7674728328156437577760) (lf 93469629776035) (lf 93469629776035)) (lf 100344827939109294114947140) (lf 1024123) (lf 138550143057966))) (node (node (node (lf 598041) (lf 1153022669072302092) (lf 598041) (lf 598041)) (node (lf 130304812884109) (lf 936849883871707192) (lf 130304812884109) (lf 130304812884109)) (lf 16711884953) (lf 3309861)) (node (node (lf 11879587985) (lf 1153009475469443092) (lf 11879587985) (lf 11879587985)) (lf 1515577) (lf 129757943210148) (lf 3211625)) (node (node (lf 1302559) (lf 6493974574551758274586) (lf 1302559) (lf 1302559)) (lf 1459221259950293061) (lf 7449927727) (lf 119860458373196)) (node (node (lf 1026919682362613922) (lf 7674674287159932289060) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 8707800064226900869260) (lf 140754468700348) (lf 126457662455886))) (node (node (node (lf 10403045515) (lf 6493929531958414721038) (lf 10403045515) (lf 10403045515)) (node (lf 131404458762415) (lf 1153049060572987452) (lf 131404458762415) (lf 131404458762415)) (lf 1810525) (lf 3522871)) (node (node (lf 151736094490645) (lf 1153049057888632852) (lf 151736094490645) (lf 151736094490645)) (lf 94905178124557991190806554) (lf 7047258185) (lf 3473779)) (node (node (lf 52231030431771) (lf 1153024869035114522) (lf 52231030431771) (lf 52231030431771)) (lf 126458200121538) (lf 958515) (lf 94568603549726)) (node (node (lf 7046766631) (lf 7969849215037097885734) (lf 7046766631) (lf 7046766631)) (lf 1071971074416656582) (lf 3162371) (lf 9150512914241415659596))) (node (node (node (lf 1171471) (lf 720654012013346830) (lf 1171471) (lf 1171471)) (node (lf 97318524526761) (lf 140750642462788) (lf 97318524526761) (lf 97318524526761)) (lf 6376054815) (lf 3342661)) (node (node (lf 3825410071) (lf 720658410059857942) (lf 3825410071) (lf 3825410071)) (lf 139100906021037) (lf 909355) (lf 3383707)) (node (node (lf 855771900802187414) (lf 7969786161343779700768) (lf 855771900802187414) (lf 855771900802187414)) (lf 6107553867) (lf 1892567) (lf 102266124582956)) (node (node (lf 15637881001) (lf 8117423173124600873008) (lf 15637881001) (lf 15637881001)) (lf 14027440272) (lf 3260685) (lf 846773493613166640)))) (node (node (node (node (lf 1161964990027153418) (lf 7010438364923710062604) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 90673421238059478307651596) (lf 1153049059767681072) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 119311441649815) (lf 3326231)) (node (node (lf 3288473613) (lf 936826794127523854) (lf 3288473613) (lf 3288473613)) (node (lf 103366442524836) (lf 1153049062452035672) (lf 103366442524836) (lf 103366442524836)) (lf 1585318752055590944) (lf 3375457)) (node (node (lf 10404224882845061103626) (lf 7969849206241004863510) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 139650795946142) (lf 16980484325) (lf 113261777895476)) (node (node (lf 10773132750418941878306) (lf 936836689732173856) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 112713566560397) (lf 68727329366077) (lf 136351522422836))) (node (node (node (lf 1384593) (lf 1153029266142167052) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488486540) (lf 1153040264211398712) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 51133398278171) (lf 3309863)) (node (node (lf 1204243) (lf 8560117993903508357140) (lf 1204243) (lf 1204243)) (lf 101716906541208) (lf 13208364209916567371846) (lf 3359083)) (node (node (lf 52229017165851) (lf 8117288053041151606810) (lf 52229017165851) (lf 52229017165851)) (lf 1630279) (lf 16040911055) (lf 139651667968076)) (node (node (lf 10847144907794660253730) (lf 1153042461892509732) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 1695823) (lf 1720444884832075838) (lf 126458199326806))) (node (node (node (lf 13624369291) (lf 1153003977508569102) (lf 13624369291) (lf 13624369291)) (node (lf 131404458745999) (lf 1153042463637340222) (lf 131404458745999) (lf 131404458745999)) (lf 8389369933) (lf 3359035)) (node (node (lf 1237015) (lf 6936669408524805292054) (lf 1237015) (lf 1237015)) (lf 104466222637226) (lf 108807751456828358694338600) (lf 3424633)) (node (node (lf 52231030431759) (lf 972862188216320026) (lf 52231030431759) (lf 52231030431759)) (lf 5436416071) (lf 13651140117477859147826) (lf 126454441230366)) (node (node (lf 3825606697) (lf 1153040263003439142) (lf 3825606697) (lf 3825606697)) (lf 1071971074416623758) (lf 3416479) (lf 9371927891819419615318))) (node (node (node (lf 9961593105864873607183) (lf 1153012773601722382) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 97318457376912) (lf 1153035867104346182) (lf 97318457376912) (lf 97318457376912)) (lf 69825364451415) (lf 3260743)) (node (node (lf 5972893717) (lf 747680007824130070) (lf 5972893717) (lf 5972893717)) (lf 138551150198956) (lf 1941707) (lf 3506559)) (node (node (lf 1318945) (lf 1153018272367902752) (lf 1318945) (lf 1318945)) (lf 13758980235) (lf 1693419988130267192) (lf 119858310889516)) (node (node (lf 3154468899) (lf 7674728336952530599984) (lf 3154468899) (lf 3154468899)) (lf 6107586579) (lf 3211535) (lf 101161714303032)))) (node (node (node (node (lf 1335443) (lf 1153009474932572172) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 7969849224932702535736) (lf 95119232770189) (lf 95119232770189)) (lf 1777753) (lf 3178785)) (node (node (lf 5436219409) (lf 1153049057485979662) (lf 5436219409) (lf 5436219409)) (node (lf 3825623079) (lf 140753058463838) (lf 3825623079) (lf 3825623079)) (lf 811043) (lf 3375461)) (node (node (lf 120407194820747) (lf 936831192174034966) (lf 120407194820747) (lf 120407194820747)) (lf 13624729795) (lf 16980484269) (lf 1687630)) (node (node (lf 99517413499043) (lf 1153040262600785952) (lf 99517413499043) (lf 99517413499043)) (lf 114912724033677) (lf 14020088513050138345532) (lf 119859250413626))) (node (node (node (lf 1006739467) (lf 8560280119092047478796) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349391) (lf 1153049060304551992) (lf 26941189349391) (lf 26941189349391)) (lf 104576584825608357357895706) (lf 3211569)) (node (node (lf 10134659219) (lf 1153029266679037972) (lf 10134659219) (lf 10134659219)) (lf 136351858360472) (lf 128108608413863) (lf 3375473)) (node (node (lf 34636831121423) (lf 6494001596149522546714) (lf 34636831121423) (lf 34636831121423)) (lf 12027736546106405347394) (lf 16040714415) (lf 138552827412566)) (node (node (lf 95668787273890) (lf 8560081975002093977638) (lf 95668787273890) (lf 95668787273890)) (lf 52232104501263) (lf 140754603065534) (lf 126458467762266))) (node (node (node (lf 9887797121270329483274) (lf 7010456380421731205134) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8781505959783715651726) (lf 8560181070686570725444) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 16980353229) (lf 3506491)) (node (node (lf 86871620378770) (lf 693636812295585814) (lf 86871620378770) (lf 86871620378770)) (lf 104466155389082) (lf 128108541542568) (lf 3219847)) (node (node (lf 88521357582479) (lf 1153049058291286042) (lf 88521357582479) (lf 88521357582479)) (lf 5973286981) (lf 8389566565) (lf 8043744273325080887326)) (node (node (lf 11879653543) (lf 7674674293757002055728) (lf 11879653543) (lf 11879653543)) (lf 5436465229) (lf 3211529) (lf 846758100450377748))) (node (node (node (lf 113811198828687) (lf 8560081961807954444302) (lf 113811198828687) (lf 113811198828687)) (node (lf 483379) (lf 1153049061244076102) (lf 483379) (lf 483379)) (lf 69825364353055) (lf 3457357)) (node (node (lf 10268893333) (lf 792716004097916950) (lf 10268893333) (lf 10268893333)) (lf 4228341791) (lf 1663147) (lf 112160789856286)) (node (node (lf 10805821592) (lf 828750298675085344) (lf 10805821592) (lf 10805821592)) (lf 14698504387) (lf 17249018041) (lf 139649520484396)) (node (node (lf 11611234467) (lf 8117504237917893689392) (lf 11611234467) (lf 11611234467)) (lf 14832672917) (lf 3326223) (lf 936852083230507068)))) (node (node (node (node (lf 204817) (lf 7674638245168773726220) (lf 204817) (lf 204817)) (node (lf 130304812916909) (lf 7674728341350577111096) (lf 130304812916909) (lf 130304812916909)) (lf 8120901657) (lf 3178789)) (node (node (lf 14026940559) (lf 6493974571253223391252) (lf 14026940559) (lf 14026940559)) (lf 4228177943) (lf 107598678076773038304280612) (lf 3424615)) (node (node (lf 981886983952621714) (lf 1153042460952985622) (lf 981886983952621714) (lf 981886983952621714)) (lf 1459208065542299714) (lf 909391) (lf 1884262)) (node (node (lf 125905692598437) (lf 1044923081460269088) (lf 125905692598437) (lf 125905692598437)) (lf 130305886822541) (lf 141304224522429) (lf 113263388508236))) (node (node (node (lf 9597722763) (lf 1153049057351761932) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 1153035866433257532) (lf 34637770711055) (lf 34637770711055)) (lf 14765744282) (lf 3391797)) (node (node (lf 1220629) (lf 8560226080294565445652) (lf 1220629) (lf 1220629)) (lf 94905178124558541550665770) (lf 66527500755045) (lf 3482023)) (node (node (lf 34636696870935) (lf 1153018271965249562) (lf 34636696870935) (lf 34636696870935)) (lf 118211393151171) (lf 1657385143260282928) (lf 139652607492186)) (node (node (lf 1384489) (lf 1153022670817132582) (lf 1384489) (lf 1384489)) (lf 114912858267791) (lf 141304291885304) (lf 136354877866086))) (node (node (node (lf 112159850864778) (lf 6493974567954688507918) (lf 112159850864778) (lf 112159850864778)) (node (lf 3288719405) (lf 8560226106682844512324) (lf 3288719405) (lf 3288719405)) (lf 8523604059) (lf 3178821)) (node (node (lf 117658348609682) (lf 6936696430122569564182) (lf 117658348609682) (lf 117658348609682)) (lf 68723570860077) (lf 909421) (lf 3441021)) (node (node (lf 105014032031895) (lf 8560036935707285307424) (lf 105014032031895) (lf 105014032031895)) (lf 7047159881) (lf 2040039) (lf 8486529181489698734110)) (node (node (lf 12416524453) (lf 7674692308155511570480) (lf 12416524453) (lf 12416524453)) (lf 114912858316945) (lf 3326217) (lf 846764697520144416))) (node (node (node (lf 927837191354318991) (lf 1153022669206519822) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 31339638464533) (lf 990906273539784784) (lf 31339638464533) (lf 31339638464533)) (lf 6376071249) (lf 3424599)) (node (node (lf 10805780629) (lf 8117396137233185439766) (lf 10805780629) (lf 10805780629)) (lf 8523341871) (lf 1024109) (lf 126454441230366)) (node (node (lf 2617548835) (lf 846764697184600096) (lf 2617548835) (lf 2617548835)) (lf 51132727140421) (lf 141303956185305) (lf 117659421818926)) (node (node (lf 12550758563) (lf 8117540266714912718896) (lf 12550758563) (lf 12550758563)) (lf 14765555860) (lf 3277077) (lf 1044938474623098940))))) (node (node (node (node (node (lf 286739) (lf 7674485122781442850828) (lf 286739) (lf 286739)) (node (lf 33538393350157) (lf 1153042462697816112) (lf 33538393350157) (lf 33538393350157)) (lf 52232641372183) (lf 3227927)) (node (node (lf 3288473615) (lf 1153029266276384782) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447573) (lf 1153049061915164752) (lf 103916265447573) (lf 103916265447573)) (lf 6241787937) (lf 3490139)) (node (node (lf 14564139161) (lf 846759199626461206) (lf 14564139161) (lf 14564139161)) (lf 140200551768223) (lf 8389501005) (lf 136350985551916)) (node (node (lf 1351717) (lf 1153029267484344352) (lf 1351717) (lf 1351717)) (lf 100344827885064449117683724) (lf 1040507) (lf 139649654702126))) (node (node (node (lf 598057) (lf 7674692288364302270476) (lf 598057) (lf 598057)) (node (lf 6936768500368374268044) (lf 8560226100085774745656) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 136354006220952) (lf 3326245)) (node (node (lf 14027071633) (lf 7674584206371291693076) (lf 14027071633) (lf 14027071633)) (lf 8120639541) (lf 129757741613220) (lf 3228009)) (node (node (lf 18144022454295) (lf 6789122479731647971354) (lf 18144022454295) (lf 18144022454295)) (lf 13758931139) (lf 8523735119) (lf 125358016593996)) (node (node (lf 1026919682631049378) (lf 1153024869706203172) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 8707854109071898132620) (lf 139104060407996) (lf 138552290541646))) (node (node (node (lf 11476787339) (lf 6789077437138304417806) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221903) (lf 1153035866567475262) (lf 131403519221903) (lf 131403519221903)) (lf 6241869901) (lf 3227961)) (node (node (lf 12147925139) (lf 5903651740395191353366) (lf 12147925139) (lf 12147925139)) (lf 105016045559963) (lf 7047258153) (lf 3252619)) (node (node (lf 34636696838159) (lf 855768597904474138) (lf 34636696838159) (lf 34636696838159)) (lf 126458200178887) (lf 811091) (lf 95668115193886)) (node (node (lf 3288670245) (lf 1153030367398641702) (lf 3288670245) (lf 3288670245)) (lf 936862535504150670) (lf 3195139) (lf 8043744299713359953998))) (node (node (node (lf 9961448981879765196810) (lf 8560009904213916385294) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 97318524526737) (lf 1153049061109858372) (lf 97318524526737) (lf 97318524526737)) (lf 8523604047) (lf 3162439)) (node (node (lf 5972893719) (lf 8560009908611962896406) (lf 5972893719) (lf 5972893719)) (lf 139100905971885) (lf 614443) (lf 3408255)) (node (node (lf 855771900802187406) (lf 8117360113933724549152) (lf 855771900802187406) (lf 855771900802187406)) (lf 13893214411) (lf 2039929) (lf 112161729380396)) (node (node (lf 1400875) (lf 855780692532379696) (lf 1400875) (lf 1400875)) (lf 14027423888) (lf 3293453) (lf 140749300326448)))) (node (node (node (node (lf 1204363) (lf 6493974566855176880140) (lf 1204363) (lf 1204363)) (node (lf 103915728511147) (lf 8560136028093227171896) (lf 103915728511147) (lf 103915728511147)) (lf 14564384919) (lf 3162395)) (node (node (lf 5435957261) (lf 1153035863346249742) (lf 5435957261) (lf 5435957261)) (node (lf 103366442524820) (lf 1044956066809102428) (lf 103366442524820) (lf 103366442524820)) (lf 827491) (lf 3408225)) (node (node (lf 10404368998033136959498) (lf 855766398881218582) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 4765294659) (lf 15906676941) (lf 1523770)) (node (node (lf 10773348923201055662114) (lf 8560226086891635212320) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 121509793849485) (lf 14020088513050675347548) (lf 7600977391653600460852))) (node (node (node (lf 1384601) (lf 1153030365653811212) (lf 1384601) (lf 1384601)) (node (lf 8707709974640019669132) (lf 1153042463234687032) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 51133398212635) (lf 3326247)) (node (node (lf 1543675923) (lf 1153022669609173012) (lf 1543675923) (lf 1543675923)) (lf 136351858458792) (lf 13208364209916567371814) (lf 3391851)) (node (node (lf 18144022421519) (lf 720660609083113498) (lf 18144022421519) (lf 18144022421519)) (lf 47834058006599) (lf 16040911023) (lf 119860592590926)) (node (node (lf 96218610196643) (lf 140748494979108) (lf 96218610196643) (lf 96218610196643)) (lf 52232238784583) (lf 1720444884831944766) (lf 136353804124246))) (node (node (node (lf 1155085) (lf 5903651735997144842254) (lf 1155085) (lf 1155085)) (node (lf 7010555477762724118670) (lf 1044939574134685758) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14832853197) (lf 3391803)) (node (node (lf 5838725143) (lf 7010456384819777716246) (lf 5838725143) (lf 5838725143)) (lf 104466222637210) (lf 136904835916005) (lf 3449251)) (node (node (lf 88521357615255) (lf 990876586725834778) (lf 88521357615255) (lf 88521357615255)) (lf 5973286983) (lf 8389599349) (lf 136350046027806)) (node (node (lf 7046832169) (lf 1153042462026727462) (lf 7046832169) (lf 7046832169)) (lf 1071970524325265550) (lf 3514795) (lf 9150621013826612281444))) (node (node (node (lf 113810124972175) (lf 6936768483318561112078) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318323159184) (lf 990900775981645894) (lf 97318323159184) (lf 97318323159184)) (lf 69825364451407) (lf 3293511)) (node (node (lf 3825475609) (lf 1153012774138593302) (lf 3825475609) (lf 3825475609)) (lf 138551150149804) (lf 1941675) (lf 3539327)) (node (node (lf 1297054836638023696) (lf 7010591498306157215776) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 13893198019) (lf 1693419988130136120) (lf 126455380754476)) (node (node (lf 3959808043) (lf 1153029268558086192) (lf 3959808043) (lf 3959808043)) (lf 14832836805) (lf 3244303) (lf 855787289937690684)))) (node (node (node (node (lf 1597587) (lf 1153011673955860492) (lf 1597587) (lf 1597587)) (node (lf 103915460059277) (lf 8117423177522647384120) (lf 103915460059277) (lf 103915460059277)) (lf 8120901719) (lf 3211553)) (node (node (lf 9731956877) (lf 5903633724897170210836) (lf 9731956877) (lf 9731956877)) (lf 4228325415) (lf 1876069) (lf 3391845)) (node (node (lf 120409073901723) (lf 1153035863883120662) (lf 120409073901723) (lf 120409073901723)) (lf 111063963566275) (lf 15906480301) (lf 1753174)) (node (node (lf 125905692565667) (lf 990879885260718112) (lf 125905692565667) (lf 125905692565667)) (lf 121510062301325) (lf 114852565098911132447113276) (lf 126456320278586))) (node (node (node (lf 1812045835) (lf 1153042460281896972) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994343) (lf 1153025970828460092) (lf 34637904994343) (lf 34637904994343)) (lf 104576584825607806998102042) (lf 3244337)) (node (node (lf 10403094675) (lf 7674737328758622568468) (lf 10403094675) (lf 10403094675)) (lf 1116994424494424216) (lf 1071984270166769830) (lf 3408241)) (node (node (lf 52229017165839) (lf 7010510430214329516058) (lf 52229017165839) (lf 52229017165839)) (lf 12027736550504451858498) (lf 7047094321) (lf 139652339056726)) (node (node (lf 126455112851618) (lf 1153018272770555942) (lf 126455112851618) (lf 126455112851618)) (lf 100949364644900102929465414) (lf 141304359002361) (lf 138553095848026))) (node (node (node (lf 1207006484530069517) (lf 693632414249074702) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8781505959783715618958) (lf 1153030369411907652) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 138553297944780) (lf 3522875)) (node (node (lf 963857191877664914) (lf 1153006177068728342) (lf 963857191877664914) (lf 963857191877664914)) (lf 1548349) (lf 1117020816129425576) (lf 3375485)) (node (node (lf 105014166282391) (lf 7674584212968361459744) (lf 105014166282391) (lf 105014166282391)) (lf 7047028805) (lf 8389566517) (lf 9371909846634584522782)) (node (node (lf 12416524455) (lf 828759094768107568) (lf 12416524455) (lf 12416524455)) (lf 663631) (lf 3227913) (lf 792716004433461270))) (node (node (node (lf 783713206245908618) (lf 1153018271159943182) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1482805) (lf 972891875030270032) (lf 1482805) (lf 1482805)) (lf 6376104025) (lf 3359055)) (node (node (lf 10805780631) (lf 1153018271696814102) (lf 10805780631) (lf 10805780631)) (lf 8523341883) (lf 130857723052202) (lf 113260301500446)) (node (node (lf 10805821584) (lf 8560118000500578123808) (lf 10805821584) (lf 10805821584)) (lf 14698504331) (lf 16712016089) (lf 102266258800686)) (node (node (lf 12550774955) (lf 936845485825196080) (lf 12550774955) (lf 12550774955)) (lf 14765719748) (lf 3178773) (lf 972880880249536572)))) (node (node (node (node (lf 335889) (lf 1153018271025725452) (lf 335889) (lf 335889)) (node (lf 130304007577741) (lf 891813887597920312) (lf 130304007577741) (lf 130304007577741)) (lf 16711885015) (lf 3195173)) (node (node (lf 10805715085) (lf 6789122476433113088020) (lf 10805715085) (lf 10805715085)) (lf 1396149973103820838) (lf 107598678076771388835266596) (lf 3457383)) (node (node (lf 981886983952621706) (lf 1044917583902130198) (lf 981886983952621706) (lf 981886983952621706)) (lf 11953940561512800755778) (lf 909359) (lf 2031736)) (node (node (lf 125906229502117) (lf 140748226543648) (lf 125906229502117) (lf 125906229502117)) (lf 130306960629901) (lf 139104127525053) (lf 117661435084876))) (node (node (node (lf 10403029131) (lf 1153002877996924942) (lf 10403029131) (lf 10403029131)) (node (lf 97318524510351) (lf 1153040264479834172) (lf 97318524510351) (lf 97318524510351)) (lf 120960977551514) (lf 3424565)) (node (node (lf 1243022086067363858) (lf 1153035863748902932) (lf 1243022086067363858) (lf 1243022086067363858)) (lf 94905178124558541550665754) (lf 8121032807) (lf 3506545)) (node (node (lf 52228882915351) (lf 828747000140202010) (lf 52228882915351) (lf 52228882915351)) (lf 127008023109831) (lf 1657385142991847472) (lf 138553766936676)) (node (node (lf 2751782949) (lf 8560136018197622521894) (lf 2751782949) (lf 2751782949)) (lf 131405666967695) (lf 17249059068) (lf 138553901154406))) (node (node (node (lf 918828891648401546) (lf 6789122473134578204686) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288719401) (lf 1153035866970128452) (lf 3288719401) (lf 3288719401)) (lf 6376087583) (lf 3195205)) (node (node (lf 1253401) (lf 7010483406417541988374) (lf 1253401) (lf 1253401)) (lf 68723570810925) (lf 893003) (lf 3473789)) (node (node (lf 105014032031887) (lf 1153012774809681952) (lf 105014032031887) (lf 105014032031887)) (lf 1663051) (lf 2040023) (lf 9150611968144450551838)) (node (node (lf 15637749925) (lf 1153024870511509552) (lf 15637749925) (lf 15637749925)) (lf 14027440332) (lf 3178765) (lf 846766896543399972))) (node (node (node (lf 927837191354310794) (lf 7674692289463813898254) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 33538661720085) (lf 8560280156475442823248) (lf 33538661720085) (lf 33538661720085)) (lf 6376071201) (lf 3359067)) (node (node (lf 12416393365) (lf 828744801116946454) (lf 12416393365) (lf 12416393365)) (lf 8523341855) (lf 893005) (lf 136350046027806)) (node (node (lf 11208532131) (lf 1153024869437767712) (lf 11208532131) (lf 11208532131)) (lf 44535388872717) (lf 141303956054201) (lf 119858445107246)) (node (node (lf 1417261) (lf 972874282844225584) (lf 1417261) (lf 1417261)) (lf 120960776175764) (lf 3293461) (lf 140750105632828))))))
set_option maxRecDepth 524288 in
private def p19098 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x163a5a6c50f0652128a59dc5130b452bd620b8a8a95e3144c22a85a09597029c0b94abf87d2112c54fc36308611b96434813110991b6e1b284308dab02e406a46d383c6136233cc6790cfa1022367c09b00f90f1e27883c68d9b28cc2b48a8a8d8f0c441a246c58b8a172211ac52b04691b0617b8abe8d7b162c54f46bb83c22d32359c58715e11ac62c48b3a8d570bcc57a46a781fe2b2a24dc48f093512b624884ac895f124425746738db619ca34bc6db0d2d176e37285da8d371b9434d400d8d660032311c6b30c45179635985e48c731acc31c45f18d6617c2336c6b30cd919ae36386a68cc31b1c330462b8d8e18aa303c6c70c0d17ee36385fa8cb71b1c33546458cb61912354c6bd0d611a2e35e86ba8ccb1b3c366463f8d9e18fa32cc6590cc91a0632c86aa8ce31964338465f8d161aa2316c68b0c59189634586248b8f1b542e346298daa197a2e2c6d30b89177636986288a9b1b142a645db8d821532014c5dd005117562ed80288ba7175401445c98ba600a2006c5c90019172e2e5800c8b8f171c00642c188e20bec08582bf0a96161c16084e709ca16c437386db0d0210da15ec58b05790b162c582c4857f162c15f42c38b160b0a2c7c5850b1d165e2c285968b2b16142ca44358b1210d221bc589086d10c62c4843088671624219449d891e1272593c533164d2bae0508aea95ff14d457f4b0d8a4e2c3256fc1d315bd2b460ec8ad0954b16145524817840e080c40b45c58b8a00325b8c077008e2dbe02484f696db225409489548ee71e1412e877296d702741dd8b69809201e25b3c5050316082a5b2c10502f52cd61b383ca8a4b12442928b648db32cd436c4b65835612ba371c5850dc52d8e2aa85030b2316142c846418502082c32086338d7a18ca5b0c9a7116609f45084b5f8c1e04322c9c5850b252a7e0f78a9e96bb083c27b4af187d211b421946e38b222bc4371467b8d7a19ea5adc46d0b552d662c581ef05e60af234cc6bd0d31175e36385d700512d1e0148b4703192d5e07c803096ab10340b446038da6180a5a6c103169917e636a85f88c7718ec34585f28f9702bc06847c988b2116c22e87c88f8f1f1c3e684610f951f1e23184670f8d2b9e07d80d48bc32b9c2f046438d9e190a5a9c5590d871b3c361854c8c7b1b6c31e45eb8da617aa329c69f0ca52d4636a85e0969f04145a6c0a500612d2e0538030969318140684b478c3e17525a2c0a702f51886363862096870274018411f820e00c208ec11f001e04722d7c58b05ee16ba5a0c4510b412cfe05281788cfb1b3c33e4af9815200c232bc65b0cad1a7e35e869e89d313a457c865295ef162c17b8af68dc71b8c5814b3d95821b5a59dc3e908b210c259cc58b0216117c21a4b3781520f9a59ac6db0d1d19de3728676896312442584b33813601e2598c32700352cbe1b383a088830dac227844096572cac169460f8da6183a596c61b0bb317640144b2b89ea1102323c6c70c8d2ca60ef84d88c971a2c3254b27860616d22e8c51b0ba11ac635884e8964b033c49045cd8b9a1b62583c58906c6141c5834b2383f613da590c1fb06060b5258fc329074117462e885aa963b07ec18182cc8cff1b9433f469389c616aa2d8c5870b6117462c286e30dce17442e686d70d022c722e7c5cf0d251926014864905512c7621a843309be150c2c74b1b81720372135c51b0b5509a6135802d04d116b6294858705fa16b258cc37306de006a58bc5870a4216b256ec36715b92c560ec81d309491ab62e886ad09d11a1e2e78686962711bc2c38b130b1e1b5c2e886e3155d2c4e23783650a4e161c2a185ab157610c2588c6db0d010da61b6836900352aee55d8680961f005c08d4b0d88e616aa33ac6bd0ce92c2e36c86db0d6d2c260bb86b495bb145c56e4b078dce173434086e30ba21b5c225858f0a8610c2582c51b1607161c2d64b018a1a129257fc07503f60c0412a4afd83f6095257dcaf10dc51a76367869c85630ac427444b1866212c257cc6bd0d612bde13a82bc846b1384273853d046a0ee257ac1ef04ea0b122d5c5870b552bce33f8af18dca1b5a577c1b50a5e06da324c6490bb31acc2ec4aed814a05ea575c21b00b52ba62fc8ae78daa185a572c08b02dd2b8e571896103a225aa571c1cd039e25da570c0ff00612b4625a8ad095bf05fc0d14add83ee13da56dc10715a92b662968ad786ce13da56ac1d700612b4e05b80ca95a306dc00c8344959f268429b8990959b088402d4acb816e0a240654ac980b6017428b8228958f027c0b8461f8daa187a562c1d302fe06da333c00500520ccc2e986558da6199a326c5850c9a19542e885cf0dae1a1c21984350a86137c2cb4ac38a1a168a08ac535079d0446088811500352b06372864c957f161c13a82c5154216b255ecaad09152aee2e686e695730f4c1b08388956f0f4c2464ab5833e08aa24fc48f0ab2141424f4ab38c0e1b1c2f74ab186d61102557c5870a4e16aa556c1770d192aae1b8843a9553067c553c329094d2a962ab850905be1642551c5870b5d2a86373864f8db6193a54fc2730579127e0c5849e953b0f4c2454a9b8b0e19fc34085d10b9a1b5c373858f09ba16aa357c37108850ac636d86ae855f0ac401782ae82ef1b94371417582ea00ac0bb4315862a0d2254cc45108752a5e015802f04dd) (ReplayFast.packedGroup 6 0x340e07d80d69a031bdc37c846f0e0533fe04b805a99fb027c0184cfb87760efc27b431d86960c3c199831d19f318a43344ce9878e0d9c1e28c530a6a33a21e1c2e7187d0f061e083c309ed091e11f824709ed33de058827d017d16f62ce85bc99eb06fc0be8190985f0384057813f185d33ce5fa80c099e3011c11f807a99df00e40334ced845208bc050805c982702146094ceb8bfa0302674c03d00ed339e0458b47806e01423ddc0fd013e05ea395c39700b91ca60be8b468e4f1eec38f44bd8e561ca425e872699cb026c121826c99c700f403d4ce1805a00ac15b4cc981ea332266fc0e301a1337608382b68f7712fc26187ba99b711641f4843299b32d440284cd798b60f9266ac0a3072a0f9a669c0a307c133461cb8ccf81460f9a666c02d02f5332e27584ef04a930ce07d8c32999302d40654cc7816a03d406c4cc582fe06824d9c23d1365330e0fe82cc9983129c0ef84a28f130f641eb8788997f0404569449b8aa2126a65ec099172532e665c82d29977045c16a8cb989ea110a65bc0a516c932d61f484369967033c48d4c7f98fe1b22658c5f10c2532be17185a297472e8c2d54af387d211242c78af30db52e462c78b910ad503e607c80da995b1a6c36b4cab8dbe1a2c29c4ca980560352653c51104593296261856a994711542d34ca188a2169a64fc6570dde2c0a641cc83093918d6046826300a22d4431a4c9d990615aa64dcb0309ca0af235cc6650d7118c63568630993330045814c9783be06a22edc2710bb532561988b0d08e61bac33d83b69927112436d86870dc21652648c51b09fe0f6429c4c8f83d60af2646c4b916992aa628b8aa899170dac1ba832a851b1bac37486990cca12742b6818705193226194850f094e0a2c1fe4c8785160ffa34bc6970d6d304660886e8990b130c24e8c830ad9126e261849a99071a5c3654c81820a2b2a268c50f07420ea425180a309a200c263fc1770b552f562ab82db0b211a8658485aa8c8b0ca41fe45258a222f52151c52503561a8432282a298fb0f7c1f3809d079d31ee09d8c2298f30214094816e98ef00f404b805b00ba306403b8c7586ce14d46284c73866617d633885f4875714bc12843a3815e030a1cfc3ab09da0e8a1c7c39f071e13da325c1fd05a517fe32585fe98e312ac0d64c6f8a221292317c4ab035a0ce4338862e98db023c2e44c6b811631a60578c678ba631962fc80c0892f13bc27a83a6879b0264018432596a218a402a832503fe125c0d443c7878e0f32631c489151530ee61d861c98c30c7432c85e898bf136462ec02f084d316e015842698b3028c1f24be9805e2fa262bc10302f52dde1b58b76966b14c459a4c558a660c1c2da4c5389d613c41d34c518a2e2f72627c6590c0131360828426989714dc54a4c4981722b9a623c0a504da00bc0bd4c45813e2d92621c3510bad310605483e4987f14542d34c3d87160e6427b4c3981c202bc0a480c1187201a261dc5dd035930e62fd85ee986f0ef41f24c35815e0302617c0c117ea1f2a2f3c1d30369063625084da800f00940108027031a18942ff85e7017e00040284003804a00840018007185d30ce20680d89863160426c42b38b020aca617c051185b2fac0604c2b813a0f8a614c0b10181309e01f805c984b18942ff4c23806a01a40298c2196a217b260fc0bf17ea034260ec02b07c101ae01a806a983702cc08780d10c0e184260cc03d012e01e22a4c58b0a921aa43758b028a93152460bcb03182b2a8415e4c13825e038c60580b30bde181c0684c118cca15b2607c41708b227fa606c087010a258a07fc0ff050e0ada605c03900d13026049808910b9300e0168c02980f03e415a496792ce27f424489f4980b02ec00d4c0380560ad2600c6650dd12ffe38782d90e092ff62d88aad09192ebe1698baf059d2fee284859497f307dc1684bf781ee036a5fac5f90c092fce01f811a97e314a42d84bef827621825f6c1cb0bb1164e2a7859297d717942fe4be9805609b206bc0b901ad2f9e13882a097c71a1c3768be297cb062c2ac849c97c70bec55146bd85b61af25f0c1f304592f7e0f9825497bb07cc27b4bdb82160b0a5ecc18b0501191e55d84348c6f18dc32382a897872f0c2da4bd781ea03525eac19f09492f4e596816e97a3175c2f74bcf8a9e2dd25e6c4f504592f2e13a82be979303ec06d4bc7805a00bc0b94bc5897212925e1c4f305992f0608182b4977f0c9c1fb4bbd80560f9a5ddc2c70239088e11184f6977303dc06a4bb7833e14442534bb585c6169a5d9c53509ed2ec6163830a975f07ec1864bad8a0615542c74bab808e01fa5d4c1f705992e9e020805a9683065411444cf899e2d3254dca9909da2d02218ca9b0862137c271858f15f616aa349c1770d2610c25d2c68708652e8e57d859097430c441a04b9f81fe0ab25cecb1108612e6e18e8b998cb200a25cbc50d0b410a36152828c972b14342514b93808a01da5c8c5cd0d952e3e05c8b8d81f203525c5c551097a15b25c4c1e509b11a0e33286828cfb095412b81f9036d1026204867d0d052e1e0fd82cc970b067c14646cd8d9a2a525c1c44f06520fda5c0c5c70bd92dfe30185c8963f143c58f4b7d8a261682599c04516652dee022807896f313b42d046b1888e0d8c3584b77889e10ea54fc447153d2dd62268b738a0e)) (q (ReplayFast.packedGroup 6 0x117454f418f8542063c2a986ee85430b5c57b429f82fa30ec0c8428388a210f2140c4511555063e16b82f704ea377c33286430c7e305c2d485670572182c13b82a71b220a0c14082af0ade0a8414f81c5017a02bc070817d082e10541fc8445142e0ba418581ff024a063c068460b8c161bbe38582e70e09182e16b81eb1b16327c32b85210dde182c2d7846308ba1ed42b287aa8c1711440f582d708760dc46c586570dde16bc64f852703fe118c3b4418f8c1618b431281ad1716063a3b4c7690f4207ac64f85210aca1e9254ec46715392bde0f58e02887f2de421f44e584ea0bdc270859109ca2bda701c51b193d1b0629486c0994f07dc6534be7854e2f9a57bc4e10dc5139636b84e515822bda700c53517b90b1613a82c48d2f130c34b42038986080a6ffc4fd0b1d314e1f28c529bfb0cf418b4dfb9b860a5c2574df9958a094264ec4c3193a126a657c2e3059a13bc657437986c20de26fbc1d9037137d60d584ae8d671acc55dcabb16b537ce28d8b5a9be301340904def807e34f260bc2f90a5207bc60b44f389e608b26cccd971b3210ea6f6c4fb0d5137ae08b843c9bd3169c276843a9bcf17042d24a179436167450b4de5822e36826f1c5291605378628d84fd0dc5377e32886e919352e8e28d8ba29bbb05a40b2804500f52c8e2998b229bb7290c4408149121137661828cba9baf0b2427b4dd586ce0e924f9c48713e5374e6018c569ba30b945d44179820a05e25eec51517b92d262e380e116911a4634586909b9f14342534dcd86d60e9a6e5c4910d85372625c83190945371e0fd830105a1371627a822a895f146425f84ae817f02c405f4dc3897e15b26e0c371087d359e1ea8d669b7f054c0b84dbd89f6130c29c4d9387aa14e234bc49b0d2e14e20fac1f51b2536ee00980170231048e00b81229b7304dc4b743798a161aa2189c31306f121ee43d897511b6052442f487b90f623fc09b88469b6f249c4ba813f11b536d613882829b6707dc17082d2873b0b845d4438d871a0e7427b4c8589f632126d8c04100b933b6676803f045d36be0508062874313ac27883a09b4b147c29d4b0f80262c3a56fc301170d096656f825104b2076c6d2469b8d361ad26d6c251049e14d45bd4dab89e210ea6d4c63105a9369e66084d90945129628882190da612926d2c09b04dd368e2538cc1034136860fd830105a92e765ad83e908da2e743734b41807e018224ec1f51681080e34c868b093a080c29d4d9f89720a942b64d9d80de0f1a6cdc117197103e607c80db01ea0a3a281c5030aaa12726ccc3770035365e1ba843a9b2b145c1d44d93832a0612325c6310c9530462618c1116092d9e0f48b66991f11c455146318022005408d420d84ba07a4318820c97ab00440fa8cec967b2f5459e86bc85b309cc16c8c8e9b230a9c2b64d1986963462649c45b192518be1a8862e9a9702246a54c7b811231ea635c0e318d531e60778c7897af02d45eb4c958a4e3252618c1e51861362e13a8d8a9af303ac6bc4cf781d633da687c0891a1d344e0448d129a130d5c684405581120152611c0831845363e07e8aca98e3071463842df85be1c1226bc1df09ad36060ef8d809ac70b8c6b14d8d818e0fea0c6c1df03190ace0f282b2893713ec24d406b810601aa606c0891819302604a8c088f9703843e546ab8b161aaa67fc03d19fd33c604d8cf099c7025c6714ca38a26328a64fc2f7193e2bda6c5c1eb05ee0af243dc12f026621ea6c4c2e70b45138626e84e1182d361e1b5843a823f078408f44b78a5e12da02fc32b0026017a6c2c0a300c5360e0ad8b7a9b0312840d24d7f816203b40604d7d81e6175a6bdc0a11ab9001e04d8b928007000c0034d7984fa03126bbc0a3072e309a6bac56109a535ce0948cee8c7318e430d4d71814e2d926b7c1e315f10136026804b09ed351e05383e68bcf028c6a341b7962a06da0bfc17f0bcd35b607b8b4a9ad7091c6b4c09b16e1359e1b0838484af03f40b8424f84ae13cc1274d658a1a169a6b1c2cd09de169a2d8c6ef0b612f2e373864f1795358604c8b7a9abf027c6aec03f00b5356e27e8bd49747153c5d146c183de1b026acc0e11869355e03c8077075a08cc3174d558702354601a8d509aa7134c553c50f154d33360178ccc9aa3020c0294d37875e34da6a7cc3d00b935361a985d89a1f00e46874c7b870231ea6a5c1411a1d352633880289a8f0e5402e472b81461caa5e8c039069a2f446874c39806a30e2118c567055d089e11384ef0461351613b80c29a87041467e44d78942135a159c107056533e619b8cf90641350608382b49a7f041c2134d3d813e017269dc08f06fe014a69cc03700a534de1a683329a6b07940184d33820a34c604c81789a5f13b41e74d2d81060dfc1d98c2281af053c06b4d2b806a020c0344d2981720362693c03d012e0172692c0b51865318621581430df12b2629885b4856f079415b45ff807e2b22004c5ff018900060048001070631840294d238706014a690c57f19c22d9268fc0a707c13476189832a9a37157c2ae83449a330c3c5cd4cdf8266337a68bc0e918510106020804309ed3456250832a9a270ecc09b80689a2308f40334cc583a63312687c3b100d1343609d8c0a9a17055463b4d09861e12ac19a4d0782be2e4a682c21d04d1015601a837f00a9) (q (ReplayFast.packedGroup 6 0x8326abc3511aad0de62c38378993b154464e45db8aa6176a642c551190918be0e2862e9acf13fc6b34e0783c62d3a4f4c37f0bae178c029800513d12f8e5f18983133e05344344be397c6294409a889297c704e409b888496b70ca455381871c0e0a1259ccbe3167116460f582dd16b61642654c0b919522e4a739c29105dd39c622d810e9cdf02741f24d3d807a34f25f6c35117d935e60758d7915c90b7e16f870a9cdb0c3c1a583208bab023c2ea472b810617222f3c5e70e560ffa735c3bd00f139a601684d89ccf022c69c4a5586a60d6c52a46b989f6105c35c4769882e285a346c3d90d62116433f868d0ed1082e28081e904ba082a13fc271054e09fa732c013002e0482731c04516ee04825c7c15d171d2f6607380d096cf10346198017068927a61bf8353173521d643a89e9047a26d259ec25d16cd283e2ab8dfe93db0bcc59e420993be207c10489a2915b168428a82e884ff15645ec427984f2283c13f88ac896306ac25848b1870227b213cc2791161398622683d915011af617c86bc9cbf09ac57dcafb1bfd2dd62aa8b7495df0954577824e979f130c6008a9308562552556ce5b15f62f3a54eca9d155a2aba72ec45d04d5396e2338aae9caf395c1d44b53891e2d4a649c3e91925396627e85948a972ce4273854a98d7050c09d88e497df219409f8842930b24ac5f788de8397072c1ab8c6a8933255c4c784991309395e1b383e49cab00d40418c211c290f8e04e83bd07c530966128cf699df05046774cf584222e9a458c27d1161007e010801f0c4a197c67a82a7099919b600e80210cda0342199c30f066519b6304866d06652fae0458d1717d634e2729c3510bb1341e04d8d068bc3178402b4e518252343a727c09902f539360f28ae09c97029c1f2469789f61a5a103c1c1040e08e431a460b81c2182a0b9c0f7014e05ca634c0e118d117ce31685f2983710ac2038c1a9afb0d3c6be459785ba165a06bc0f701ad05ce0a78172984330840284e499962043a723c101084d1cee22487208e4b1cec2268724968b03f45a24d3182aa34c25a3cb51168d39160a981749c5b029c7164d798c2e17e46bc4d078486341a721c5f91a2d36fe04f81031b7d1dde17b87768c73024431c82629c83026412b4e3f858e0baa71ec0851c77019c71cc5eb0c2a05ba71bc21b04d138d60168c569c67041c2bf82b49c6316742df4e2f85e61e6a716c0f702e11dd63c3825d0ee938ae22c87b89b33022c655c0e902dd2c4e27e8b128edb1dfc12e876c96ff266c540848115212dce1ab8b7e8a0f141c2a784bf19562dca697c11d023200446cc4a9f89d634ba447c88f076a29b22c7c54f0b1d1a3e5428a730762224a2a1c53106ce0f3a225c4490d1e2c442e68a9f0a86112a64ac36119292db65b689a09b230d146c84e299866103400b834097032e040344e278b3a170a712c3810766308a711c367064e37f2371c2dd03d60be429486e29bdb0abc50d444b88962dca441c129110530562478dec8dc71b8c581854518292f1627e859096b7151416141fd83fa0b52271c1770cfe0fa423684e316b5287e1988a1e8963148c258453b8b362f1429d443187d211b42184bdb82ca01140b4454b82162f6c2a58432995b15846564d938a3a364a710c9ef0932268a6b0c1511ac1364e2618d928d2719fc3494c0184d6300450b476389761d8a656c4d31529131e2638634983f12ec60f4b91822e36ca5afcb5f0bed163e27e84bf172112be27e84af195a163a3c5c51d0a3e1e2a584cb0916052c2e5858b629c3f02941374e1d912604bc4904e1b88c609aa36cc3d709fa122c36c858e9c3311245d64e1785ae328a394c011002a04820dfc1bf0e51385601a80669af7086c6bd4e138abe036a708c2e5187d383e07e8ad297670034309810c83f707ec5d94e0d87d211ac36d418f831e1c8a705c5c10f55321e5538329190d382618c8e07817a0ff2062cae901890bee1b186a885830bec160429f837e0a7a6d4c1fd1b51352e01c8d4a97cb14145f2428d8aa20a326abc1c51aad381601684da9c070d8c22383889b9303a463347a39bba026c0b442bf82120afa329c7a30ca637d26dec1bd0359060e0c181ba9b3f0b6c3854d9180ea04526c4c4fb0d73130c50b86b919491a3e347848a994b14741eb8538983f146429c4bdf807232925acc31909722e523d1c27516b1182e0578c1e8a8f07bc15e45218a3a0f5c6de449b88ba1e8a0c7c18f05430bdc582418f8ace126c2d4818f1bce182c3738b110dd6162c65184510e0a1c4c38c81eb0a161ac415083630e2e151c3548521170b159438e460b831e126c28a85670b5217042d1449b8e422f7c38287210c160b6c37385cd0dd219943758699031e1c2c5c2871b175a111424d4b858a9e14946cf8b8496f30c44195442f885e2de2652c13b1835327e2a38a9e991f0f5c29e4c3b87b213fc29e45278a3614e21bcc52706f12ade2338ab68c7318e40b743878a7237241c34c1786560ff25efc2dd0c15126e332849a97ab13c41d44b8b8aa636420cac19517a92de62c581eb0a021aa224dc49b142e0c6420a83f6942f154465247c387ae0f643e1478f87b21e3a101c55104051eae28a8d88831f0b5c305818f0e411e9629a8bde8ed3105c24546ef86ba175a160c2c11542323a271c4e3086d182e2a784e48543) (ReplayFast.packedGroup 6 0x1d643ae84490b1d051e42481468ec7130c3b1486390c6222c09781371229218e504886292c3038c07788fa91e700e471c48599d26216245bc8b7024e04b448a466d880e02cc3364841826e2102468c4d909a6077c6e748b7929204cc46848a7916e229a438c091012627544794843812221c233ec5610a6619f20a3c9851086213c0a388c69047208c4504911922221c2465c127026204cc4a3489991fe04b4465487381d222623e6c7cd10e604dc47a41bf84fa0d340df48ab9156262447088a11d2e263a455c5371155244604a8c208707027461b406b806a04bc5728e3b0c2e097466c40058bae178c1c18d23000a2e6a028c0350bae01ac2f1825d00a12366040808d07ce2042455ce87069a262a44ec3d1011e2362411c89d0a6e228a395c9610a6e25da004cae31142255c13e8008839723ec4558a27143a26940e5882280d71cac2f5806a910b0754018484592da049c47b47cd90e62112372c6e5110a260c09789108f8f1f1c3e64e9f811e024c40a4d13806a344a74ec0eb01d2038446d4d5186a60c82424c843109204d40988840983716fc536c55b0b8527864f08a8706a229b24f0c35b069a29d242ec13f1835207643b8c23103d17962fb85fd0bd6179469583d51aa1201e403808b01262072403c80f011e258a2a0c54110ba020c4074801900e20044f0475387b20f5c3a94801811e022440049e19022020c43148078116024c042880681770ff405d8b3093ab275414c89e09d3724cc434813b11d123664b1896b11b20d6c6344a0991c205244c64873825e04cc4394a05940a11ec504488d83a20d44633488b911611ec446489981de038c44c49f793ee280c24089f493ef121c23d89f6981b101c18e4c0983460a42464c84b119127f65268487148d21c66068c0910e127ce3e284c30f85031607480c502dd25a64b489f313f925a6244848513e9200e42e88d9029225a22a0c08b010a200a29fc54109ba14fa73cc48713f52c2628d8b090a4d395e72b83e68ef339e42b084d88ecf1de43b34e9984ba1e0a6e5c18d052118de0e6863701ca372a154c94b1322049c48b400981d6002415446378c6e098a610c08710c51dee3bd83d90ecd1dee12e877907aa1dea5f6c00f01b129fe53f847b150522de5f688b68007204c046800291cf021c0468800907330846954835906a11ec41c400392b2239c40981c7040a000c6344e9786a231a274ac923025e2252749c137025e247a71cce3900d13a464628bff12453a3e04e83e69d1b03ec06c4e8b82ba2c6a744c7770f0d3a1e4518c6911cd38ae2318e2a989f04cc5ffc42708022fd63e58bf51ab12fbe2068a5f81f6109a4ecc45b08ce1ee24ddc27b0e1526d61d88d0f0bea0cca4d8c15717ad07164da81c5039e07044dd41c5936a26c40e289d8936b070c0e881cd136928c66278e6c93af275c512853714611f161ec83d70f89191e22e86471ced24965ff870a9093233c495812f10a9210e4248141025604f44214849930a04a4093884890970e044928127025a212a416c70f0de6042c38c4381870224945f74381909e231c0a4892e86fb297c1c0883706fa20b21c0c37f0702298a52fca5f10660e0c54049e990ee0ec44f848178d1e0ecc1d78888839307240e689a28d930d4c4f442098412205c3644e8587b21c4a741c7170d621c62740c45d0e61383638984470e312d660d584ae8d1b1c7c38b87190d1a1c4a291c3d70a450bd617a86f288130fa42048e0c897712ec72d4b3988be111c1b18b38870b13fc3458675070a2d6429c41038206029c69a4c9b83e6144427b4ac1889a1c4a371cac102ee09d417b8c9a8a1314243714c9f816e2fca158c58907b20d8c29e86b71622327c158426f83b608641374d4b8302068219ac3b11a9617d419a404b808a012c12a4e7f86560dec5f54e7d813a041c69a45e98ce217a2635c0af19bd24960948c6a9193214c492812f11911c4639682f70e21372e07580ef112d10fe228843e98c7026c0184be597b60482250c4a1192d2f2e0ec8030956f1bac5514a7b957a2a8a162c1eb05891f366318a848f930bf4384470d87ae1c323adc93d129614dc4aa475780ea332a3aac75508d2119422f87cc8eab1d543ad84590ead1d56231845d0ea91f1e240847f14f51a763e487c689cb2354097885689771bb42e78ab685b7155c16d84e4887310e408d42a197960a82156c02b055912b625d8be488071a743328dcb095a100c2b54e7b854e15ba58acb15036939e60ef81e505212bee57d8e1a9a9f07840ee8226842b028c10a80411a9d39de22e85aa953b119c54e4e7588ba3002245c51d07ae122a3bbc2fd0eed3696059813b021d1de612e8778974b2acc22e8ba499db0ecc0364bc3860a2f0a5f8c2f917e12ace22e86ed15451a465598d2a896712cc562448b89161a4429c467984ba369217dc58905f50d0e06580150341067e28881f705c236cc0cf8aa919d906ee0dd80190685148e198852308d60d941f48679076d22c61c188b08d9320a410289a68bb7176c3644af398b60f9a372c6e5028e04d4474450588b22bca101c5050405083628f820c8b2314242c84d9389f6364a346c4470d19165e2848596895f153c2574c118aa230421d1c0e1074539ae04e8e6a86670d2c1994d73810a35ca3c5c51b0f1538560418e14997b054465e420d8a02)))) (q (q (ReplayFast.packedGroup 6 0x31741b38ca30a26041c1d484f7009a0ca416482e90242005460441cb8012044c0d18849037e04041f880b715a62aac0e58bdb1836358c09041cb8a62057c18283cb06e604820dfc00903960d9c0df84551835072e0e58c1b08a209062db868c839700240df8c1b0b6e0dc434641bf8a620f142b081be8347156c62641978ee611243b6407d99fe065c6b880a300f9065e67f853107962cd41b9806082471c8438e8ac10b1e1c7a089c5730db2297c2d9816480fb357402d800f00f90026004857319ae000c62d80630692000c62d806300b60db40078d5d19fe2d9403e8e2718b62d9458f856118ba136c0018bc90f9a065a03ece8d02c500262b98cd702261cac2b98e47001201f469f828e80fb044c24b85731c8e00243bc83fd065215842d9812317922ddc0ba800318b631742138107052209bc0d182410c6201f40cb41a9958a0a42091c5731c8e158408980090ae6000c3cc8b4d18b60f9462e8c4d0b8611546298497084e38cc07d82910b6609646ee41138ae6391c2b98c5d1c6616cc2b9800915e615841488ac5084e03ec1c6400981be15cc62681130006144422a851318b631743e68d3f0f7a0f9419484271aea15840d480fb0e4e186c00441138ae634fc09186d9022615cc62d8af30006170c3e681cb04f2340c5bd875f0d1a1bcc228886284f30f6c182815d02be084c3af892513ba209c482887f00d625ea091c57318ba33742b087990db2044c2b98af30006170c09181cb1a06000c2b987cd18ba316c57981130db215843cc85c30246072c5bd867d0f85072e141868c8247297c09287cd0ac20d1c62e8c5b082a37740b28b1d02460fbc26481a904f2126439381ca8247084c1fe8d6503521294091427987ae27cc13c8550822717842b980031a7e0ba408985b30ae62f2462d8b6518ba2bcc1898b7b0ebe14ca189cb2103fa1d7c3b041138ae6316c5b280030b86166c1748dd9060a203c08983131646297c6ee480f860a2c840b3816500f603ec5f64761836a1d82403c4490e31200e1b48b31062d1f16382825d0e111f0e0dc838c8f7b395c1cf421d843a2d72395c4550b8515464f987c50aa21f0a001c5730006170c22a872b0b32328434647998afa317a3c8c0ef1a311cae00185e18b3a144224cc823093227cc1eb872b04fa256224cc499131220c44c688e1080e1e42288c5730b850c562888da6837f1b1c1fe414783c6318a020c71f054e1c2a001c573028e14c462d80410006037e0808573084d000e0a386d90a6215cc62d879906f60d9c28b8c75075213dc2138329005e037c08380fb09b61584363854316e2049418a85610a6207fc0df820f0e4e000c5028835012217845724799828e15cc2e182810d1901062e185150b4e010410b8ad700b91e3e1b38d9488971c64390844b0e251b662b98c4c8c93155c36c46198e761c62299c8630de513ce0778648828f15cc0a344a59b2e2ddc60b426584ce0994018438d8ebe1d820cbc163032e203c3ae861a8693328c2e14147828e0c5661f85c2844713b45e6421989d613ca109c873100d06fe1098222828f051c11082170b8638442d981be832f0e043ae8196837f316c1f28b650ac20e3452f8c5f02ca2c0460c878f0c36065e4c7899908f226720a3c5b30b86158462f8197087a316c1f28b65037e297c0b283150426090403e81470e9e086425f874c862b059428a822b03e62eac3cc41bf8b86158462f8197087a316c1f28b65094a297c0b281bf0a662f745b4878f0433186c3de41bf97d2109a0cbc5c3078616cc65f85c31092316c1f28b650a2a38442b08c5f037e086410982411bba04746dd8a991b9a0d241fe8d1d084e065c58a810710060c5430c86f2862b1d8429b89f6848315842998df8843314543c4822b153207cc43341bf8ac214541e18e11043212940df811d1532322c1fe41bf8ac207fc6ee816904ca09041238c63062a037c0df87270c3506fe15787271026228c4c78977131625644ae808f037d0e3601f8c2716ee047409080b701723774299838d07f9219e6ee811c8f7b2664433899d18c224c21d3c517074d1e660a386f28aa313ec2a88c83142d0c4e18983fc8ee33a643b8478989da3712329c25d0ede194c3b242a38f321ef43c182f305450c5e18b801a8ef7093c4f987890ef621d2438ccab10b32ba468b484981f634a2418c8a112e209f44ab48118aae2f123e7c21904d113264688b9487b713241ed44c189821f3c535834b14b9201e74e889701ca227a3c7c163028e1d721ebc3d70f1d1f3654b84268f3b258407180ef11e214dc48044c98122201a1edc3db100d00263ce8ae31046000c29b881112e223840468009099231a20e5c1cb117a20c46bc89aa8c331f3409c8131123d000e4ac897712d6228c13e800282471584363884909a60cac091812510e227dc30d861902dd21262698ae30f3a22ac1edc08d07b62042401c8030f39048e00981228c37186c53f47458e8e09743a2480f9096232442c8537116d186e2408487151d186630d81cf0a6e229c30b85f90c323564621891290072b8c45583db11b11f36527847b14951e76571882312c6227440747638f9a200a3afc3d707b21e723aec7630ebe12fc3ae47cf869a2952260c4c5099213043e747618ec2284c485829b13851d863b088fb052e23aa3b0c299053a26e23acc7610ebe) (ReplayFast.packedGroup 6 0x158c092889f114202440b786170bf2229c02b876d00ea22f202bc125113e02440b786170bf2229c5a8841f084207fc0c6806f0aca015c1f384811115015e1bd864500ae134c393883c831b227c737888b0ebe14dc0c68e90800b235c20f8005155610ec6c384ed07be06fc6138b411bde00b4110840f040a0fcc253856509b61262102c8b702d106fe0028aab1b0e0f7c46b841f087613b421081bf07e62b4c1be828b0816159420784a7097a134c0e441bf800a235c01fca9b0949001646b8005007e2bc42d08225168106e620583c6815722b41a2403f800a00fc05580b702420b1c62288c88157001462280aa832f126c445870d1186223c51940ab800a103c0b482c705d5001646b81970b4213ac276840b079e065c46b8af1172e168428a841f024a0f7c002814f02a6158c665856509a60d1426485e507e62d940df802d116206e425e877b13f100161d388d7032e2e5c578841f08420f7c055820507e6158c2b2840b081e134c01883450176132426081bd0f3a121c002849b14b5081646b8197172e2bc41fe832b07be168428a84eb101239943b382c715fa06fa0cbc42111ae049431c83ad032e2b4c145853302a618644488a2f140e20dc52689ad039a08ec102806c8a67103c1d383f3016e0eb40928169058e04840198619123a266c4488a2f140e298c0718069039a102c2f785d7069629c20cbc8d70c720eb40928401032e053c30c85328c77134c225c7271d21065e46b86390ac6049420a863b02ba10341e3819707a21c8c38c845d089518ee1d383ad024a1004109853310d205bc30b85f908f6229a31cc5630c71179624d888b1076224c2f288a68c73235c24d82638c322a42036c08700da18ec1314533906e230444886911239065e1d383ad06f60d9c44b881d0a660454407819703fe18e2348c6910f9520ae40481bf0ecd20263af89fa8c7305bc31c861716a2015c404823b105518e60b786390c2a07342f588251c2a21f20ddc4b5037523862b188d98abe170246bc41f11a7158c2e048c9881e05a23b6c77508ba1db2462c35117a5126e4ec849a917b1c8c23387148937126c3d448bb88f62a1245bca9b052238fa456c0bb08f62232455c0391b49229e4618d59124121a64528869102a23a461c899e9147308c44a48a192f223a414c8982913f276c44ec9eb053223da44dc8b51172230c44d84070665225e4348c231029048e4c888bf0246252a1d0c36707420f123c8c99f1466282c5328a7301221e42438c8c1133621c44a843cb8a860f2a447c27d135d1c96392805a911b2a146258a0a8f1310f454d843b022e32fc176828b0f1114ce29988909117291c5148299122d21fe68d831107f9200e5e581851005129621d8117094a13b427a8827156a0bb21d5c4db09a600b40ec83ab00f521d638186ff18021bea24bca2513920a6c48a419d833a31ba0c6c517073e125c0c6822a90e722ec5128949150629a407580b111191cde4398e2b0e6d21ce7158e8090cf03bc07188fc90c71c0438186ff09fa2e8a402c0850116201242dc7230e263a1438c844714f51a86350853c80fb216c03e812d0266234a42dc92d11c604fc4cb47cd8f9a24cc474813f133d211604e8b928f9b1f34093812d1241166e540891d152229c453183af181907260e4859a9087369c269406b81c601aa40bc137026621321cac39507f91cee1cb83de8d1f205c447868e85d70bb417582210521068e044809510ed048e04888708007156c52f81a31086156c001856102461cec5a685610de61c9c4d08923026632b2421c00318aa156c2b081230e7631745a68d4103721c9c4918a350536274a41ac8e9133e0524434483397c61d721a4c99b0692281a418c08d011e27ea091c0030ab620c42ad8561082a048a418ca9b0d19209e45682ea8a83299c1bf883c874f0e9c2a04823820a2cfa1a4c3491239204e1ab835114ad203e07480ef115d0f561ea87148f9b235c09989528f8718641ef87668f33352c27b43c996f234741e447799d2a26823b9c9a113e626420e4c1c914691d9e3af8a808ec325e4474829b12bd1cee26c81df1aa51cae41e89a1118a39fc4aa47258a2e085c27b46d981c203ac48144ab8956283233ec3f3073d0e9e04888e6874b145c1d383ef0749186e28b822c8bc320f446289a117d625522cdca35141a2a1c53a8a671246039404a8d188b1f248c47b8537122d12ae4db84ab13e115462758bd48a87210c48841c3838626fa299cc23106d0dce4c883731295144612186ce85531c0473086f4822702ec3ad81270552044c29b89228993207c41e8537106512663af83d78e4e2a1a1e5c75b017621c41c6c8a9118a14dc45f437390e222fa1a4c0e3106e01ac448434595020c4e5038537152509e610d8dae83973a6c0e5885b025e235a137ce211419072e0948127109906fe3b684470ecd044e422893c81bf0b5417640bb959e25b203ec94f024e246a023c4c30dfd002639d87248007037c0018113037d000e004807d0006011c555811c808f06fc00180090a6214442db8af306ce328c2898dd6800701f40048531000629b42db8c5b037e2bcc21383670a26115407d84f7174e0ea419380470a8615841a2404796e2011c0fc80ba80fb037c0e5807d0227306c2db845515e501f60e58003001201f408985311556306c2db8af3084e)) (q (ReplayFast.packedGroup 6 0xe6630186151b3102ee446858f08420fc40ba838d189e02ea1a2c41f1c4e0012028c20500a2207c4f889ef068a21da102c83d14ea299c1a2889480a3204c0e78051040a03a440588b5107e0d1619980350bea01a2102c5d70cce17242f7865500d20ccc4434051917220bc44480e900a1072e7338b510c2e36620cbc48113f5063640a88a5134225b44c380e10f96073c0468b7282632d541e34097812e20d2089c43d00ad03fe45d8990812f205c70e406191862ffc490405f8266163a02bc619012e0aa2025c0b917e500162078004808f0eb41bd8401169a15943938204800b107c46b80050096011c02b805f07e6018465f80b70aca102c69782c7073a2d040b78aab087613b41d584a30931018600288d70096015c02f81750f9a0aa202fc057008e012c0028175083e235c5cb83f30b42158c205856509d613b454d83c511a222343b9858f0266340202bc047009600140ba88d707e60e7c2058c771b0e1a3c1d08c9f03961bda023c04b008e015c002817511ae0aa402f8aab0ebe264448b81331509017e30c8e851501015e023804b000a05d420f88d7172e16841fe851506562de4009806107b6065c1a280bb071a163c4f08487015e37244fd81cf150d011e6c386450842107c46b800502ea012c0cb80bb071a163c2b28bff0e4e011c098811d058e294a023c113008d012e0028175083e235c1dd805700960f7c1f38aab005a027430c80ff1336247451788910e4204bc14d85650e9a12bc3a7404b9b0e015c20f83f3000a235c0ba805f0c622c3c08e8cbf1776327c05b801b05c232242b28551008a012c0cb8be310661d14506405f80ae107c1f9800511ae05d40c683dd00be0e641d383ad0802128c2b28727124626844aa8c770593304c44a405f8ac60fcc20a87bd0a1e1f3402f8874831b001446b83bb02ea31641e44057800a235c1dd817500ae361c20f88d7000a05d41dd80570c8a065c1e58421031a047416486e5008d0b261648e6f013a0efc5c98add1b5a096456a8e72808f1bec0238e9080af0f7c66783e71556027402b43cb800a0f2c2b18bb115610f2e20f8645032e001446b8bbb031b06340ba864506f617842b28726879339bc02bc61900ad0eee57883df07ce102c2d0809d153d0eae1f983a78aca210a1cac08f0d910e1e084884a86df022467643498a0219e2193c15b19510c761b78dfc85d713fc1c3428788be152a10bc5190a0d00fe38186f708ce00fa055c9eb127a051450540979522266c096895080bf1be422e8702807f1bdc38086490de10016002803f050e107c157403f800a00fc02f809918ad017e002803f00be235c737809d07ce191473e85651c46107c083812507fa0e543938e9102b61caa01fc005083e374c01f805f883e234c20f8005012e02aa01fc03f000a085c0c6805e842f107c04bc5651711017e002841f11a6017c04b83e70c3200b46038056812f001420f88d3024a0dec32281c9083e025a0e4c3ad0aca1c9c0dfc8a31079025e60183e480bf2bc45cb85a107be0ff427584ed16f20f3a02bc3a7069100fe5558d8707bd001601f8c4500ae0fcc01f841f11ae001402f85650816103c090803d012e33fc6938acd044a0c541bd88430e4e072202fc0a3199e0e2c62c8121007a0efc3924057807e31140df88d7000a049402f899b00ae21c202fc00511ae00fc21e805f0c322bc4693405f800a017c21e861880bf06fc20f88d7007e00140928af1172e16841fe822500be00b426d83ca840b29d418e8a66837f00fc0c6ccd507f9015e048809313e900fe002843d007e06341f988e100ae0df430c840b081e166a02bc005007e06340df88e107e6107c21e85a1172e13ac27685630aca102c46883c500ad06fe0c6867d007d063600281bf1a8e06320dfc03f07e60014091841f0b86158c1bd8101087a10046b881bf1cde0ef45a183ad00ea1e3c0de87910eda27bc18e89f0837f00146b881208247107c4698af080af1c9c24d875f150500fe01f88d7000a015c6a3841f084210f40bd802d010202640918619068a1d9c734833f1b39048e20f843d172e16841fe84db09d62de41e485630ebe126c4394057807e235c20f800506f6191402b8b65024a00b404084db068a1d6c264838d006e014c05885e30bbe17ec3078c29021e03ac21589d680af35c401fc05707b6001446b841f007e08142b181bf0245081621e81250c3221c20dfcb970b420ff468e84eb16f20f12091c005083e235c02b803f087a10543e1849b172e16841fe832b09de004c09181bf07561c6438f8723179e1c6a0dfc2f110b5048e002841f11ae015c01f843d0f860ff42d08515024a059c09183011055048e4138dcb079500fe092837b073e1914193803f024614dc39581978aca134a02bc563000a015c0c6c3e7013a0486207816280af107c21e84150c8a1c6438f87231cea1c6a01fc96d103e22a45f5893c800b049446b800502be056c2b1803f19fe349c02b8101016e2b4c1ce8e6280af349c6c38cff042e089411082910842107c553805715b218ea02bce6f032d00fe46b80570f1200fa02bc00502a2235c2b1804502b6015c08080b707e62b4c090828b083e0b2417182e10aca102c0b7809d1cde0efc1dd8c7d168601d41bd8aa7100606f43c8876d0e4e28320b7c37d0c32166a02bc00502b6054410988d702be) (q (ReplayFast.packedGroup 6 0xe1e2a78e5e87030ca455382210f1d01b611c806c818b0fa4062437380220c7219fc4bf067d0db62978254869309743be41f983de0be42a4411183f204421a2c54f0ad50cfe6fa869b06910a566e1829508050c76287831c866b1a6c29c432b88a20fda18bc31716050c761948da2862f0bc465d42df947e24242028a428593209c2d242a998362b22146c5c1087d0a1613a86c284db0b945fc42638652134202ec4531561010e5bb8c2700ba010c22142438c32281a11fc45704c508762288de8835f06bc127421396320c5a0d9c929027e237209ec13d03662602107c1b91256052c4634207806a081a0e4c20f0f8e0722107c7c7132904ae4c9812b149104f60d9813c826b04d40958882826b251c09a8856836706cc46588d50272233a0e4c99f08fa26420dcc13f028a237a0d9c12b024e243a024c129009106764558cb11a19018603087b308c21ea20c2c035107105be261828c82d3028c6c28ba7187904f6497813d11c904c60788bd2824325a44b3812112c5048e1b5837107bd048624189648237028c6134113810a38e2088c1b304a5037e63f856c818b146c55d843681372de463e407b822e2caa02bc51b0d6500fe01f805680e70b7c39040718e1e1c1416e872080c3119c23187a0808f073c2ec403f807e011a02bc99b151211fc5484049810a23ca023c99f090a2a2a01fc47708f62652009c013046e08ec428401390aa08e449b40098dd218fc37586990316127c7048284800f195c2d840058246001c009800511ae011a002c005196e001c22a82790b3a048c20f859f07de0024009856507e22e541eb8e9f08a210841d680490372026c11f8c6300ea01cc1e0811f037a130401f811b0daa02b410985d90b9217f432a80c1113501260028007083e0fbc0048565172a115413c859d08a20fc465b812304d20b94024811d007d012620f8421000a001c2ce83ef001215941f88b95024a103c22540478b4213ac276840b078900fe20f87270bc215041eb40138ac6001465b8013083e048c2e080fe8027158c003845508a21674091875f09362a12004c5650da5001e00284210026318c0ed809b023e107c2e1803f0012048c0238d7b000e31241328e7307e20fcc2058aab02dd011e00480050842004c0a3809b007e048c20586af083e170c0028823008e33a402b4047883e170c1f7804708ad00fe0048123000a32dc01f81311836026c03a807104da1f3c1348aeb03aa083c024806101fe0fbc22b831d030a0442030c1230012001465b803f026201d4134807115d6306c04d826d03c6157c024819d0aca1abc22b86190e4e2a4a024c367074900fe0028cb700120494091801300ea05846728be904d2078c2b2841f033a170c22583f101fd004e00481230371002621080050012004c2888cf116660312009c009000a32dc20f85c302460b5c0098d7b0092158c5f188631a022ddc01f4049858e158c18540138012001465b841f0b86048c00982790226200420f85c307e2103c04b83448027001465b841f0b86048c5bb856301fe108420f83f1081e025c0304009800a32dc20f85c30842048c090809b18c6047c0ed80091af6341c6c187a304ca0bb4739811707e20fcc205816e80130014210812118c6076c0de809b023e051c65b841f0b86048c06f82790012103c0b240098136090c0b0826900f631bc00980490656110c0048457106e2a044cd8a6310ce0e5206fccf1013605a406f821b074a09941b6807a82d3026c12182691c6e072403d4121800a048465b8169119107261b683a482d3108416381688243001465b812082d30bb41328334818b1b3c13280de807f20042b18be30ea626441548415088a0fc445f80c504ee00fa07fcb7f01fe11e4243899e8247001459b812302d2001462081c90ac616fc2078b3706ce0b5c10e83bd077e15942af86d31ad60e4c023421d990231042b185bf166e0d9c1e8825b082a1b9410e841f16ee1b4c5a688330eb214fc5858720843b0cfc29683ce82d3001462081c9081e2cdc1b38169077e01d410e41699ae205a20e4c1c90b6616fa0e4cd71000a31042b2840f075a2cdc20081c906e6107c3698b4d012e2ddc3ae8bbb124626841648954839335c40028c410aca103c59b83670392090c1df821d843a09a20e4c005083e1b4c5a6812506f6058c6bd81c886e7090c1df8d051ad10cd62b18308862b050c4304051869a0cd2002c00500a2107c1f883ef0aca234461884d316520c5473943458ea60dca102c7771c5e3a220dfc30f06960cda0c6c38707021394099884081770d9c5b44051817635c4207800501760d140df820507be0eb41f3809d010204941f783f119a210042058051031908162b2820480c3126c0304205800a107c1a28421037e2d34092840f07e2112a0dfc005068a107c05d8cd107a206fc1f383df010202741d68565071a0e842288205074e2eec5f143a78e4e2db2102c00507de10841f8875d080208142068e908743159422287271342225454a81370dfa1bd438082170dfd0e361f784a309d613b42058c7c837f00141f78345083e02ec668837b169a113c1c681bf0ac6103c2b280970eba340454a41bf875a159439381bf081e1de21c6ce6f077a011a0c6c18d11d102ee20780bb024a00141f88421083e0d141c68bff0b1d02ee2078005083e389c05d439f98d6) (ReplayFast.packedGroup 6 0x68c0b6817d072e04620d1c16d06f60004092881f199a25b40778e6716a2185c572416d80c600040168125034621dc666896d03ba0f8466783ad103e34ac50585ed08f611fc5038a0107e205b20eec109037a27ec0ee896d010a03bc5968c7883bb0d4c1ac89ef14022de41f78b97087a090a0d1c02f005a068c0bd896c8347018c1f1817d834627ea0b6ce431151044e01b885c80c7018c055cccd12d9018e0de800113e2044c49e8063103e04640458a0b015628340ef89a303ba022c07785d908fe17f45008cf70b1d02ae00080ef037a04944624063815605b40be8a07005a018c30c8e110f560b220b6c00101de05b4089893d015627c40de812519a2349c4fd88770a862f420beca07022602ac6e08cd31cf1044e00082a5022605f4137854a82fb044c05589f1005a309c0be830f12d907761a7834b14020fbc4f7417d903e282c04588f7000206f4092840702fa057c43b83b51a5617bc3038d7d18d6167a0bec89d0001044e05589f1000200b4092814f02b625b443b8a0b01de0ed4613881f006a044a055c0ab199a152a055c9f1000206f4092817d103e07744b6814f11ee039405589fb10620d342e4830f0bd624f4687839a815700040ee896d029e23dc072817d103e0dec4f8839113de02ac041839b90ee056414c89ea861f00040a782a504df054c44f41dd82fa207c1bd89f1000206f4077808b034627ec1c88d1913dd068e2408a0a82fb0dec4f88001072e0e6c4fd89ef02fa25b40778093015505f64f8830f000204940a788f701ca05f405581a302a2282c336893c82fb27c41d78a0a815706f468c4001805e00b44ed8ad503ba07944db89a3141a05f4666896d000202ac25589fb0b3627c429d837b0b620e6c4f7826f061e0c7c331865d0c5a19546388d0904660eb467189e88a7727ec0f280ab0a7616c673c8a068a7706f40168c27127a14ec07880e90b3f163c500453b812617242f58e510a75166e4ed81e5000202ac666896d095627ec04981bd0b3604945e9459b81c603c407488f71402349445444ab800233344b68cd1023102ae506835b06ae27ec66a89ee8003282c4ed8ccd12da0794506847f140200041ab89ef199a25b41f78118800304940de89db03ca00b40178ad5199a25b440f808b00022f4c4b6802501c603c407488f7140222a45c78161016a0fcc505893d198e30cc43b89ef080227c4255859f076a17a419c4001999a25b440f808b03ba268c016802f15aa26dc0be81e5141a06f409289eb0b3621dc2d888f702b6282c49e803708fe28042f285e101d222a41f989ef0b3e177c30783f1140e000405545e586b60d5c1a889fb13de27c41de8311081a0d022f0c08b17a516c6016802f15aa26dc14e89ea8b3f207c01b808b1a460fc4503459b811626dc5068035047a34442f7862b035a0a7425484ab11ee2d9c50080f10ddd163e1f888a88ab3319433440ab927a282c055842b021d053e2b6887701ee05d40bd85591152053c49e8a0b024a020404f80a7103e27ec1d98e251a5a302c50389ef0bde0fbc2fd8d7f140115b607b8d308ab3156450383f11402282c5a2847d13f515665a28a0b08f227ea24cc4990f71152e08c896c8a933924034454783a2394a2a0c0b9029e2ee229fcc2d1aa914ee69388768a7314a430b4533812602144fd8b4310ed14a62fc8d58823314a45034045808a23dc0998a0a808b04945058137025a04e443b893d13d62f5c05c8b8d008a22a44ed8119058e0a3c4dd89de8a5f3344503847714150f260d183c88a5311ec5054519891228aa1e8c48108fe288a19ac51f097e0cd46fa43cf9b3e1c8217cc2f91c5d0e3e436829b1099087e1e8838f043d0f161e78e8f0789141e2a78de089cb05bc582428788920a1a26dc5b70f5501fe5d58b6f00fd13462f98e148993147435641b9830e14ea0a0ca3312f204cc48140dd8e46037438c413d827a05040dc440986621022260c2d70b4512f6390871d16b21c7a253c74d03561d1a252c09d16f5128e27e852681bb2c4c38a40db8356271203cc0dd01b6003c0158078893f052c46d449985fa1dfa1bac37508850d2638f818f831e1c3a18ac5610e390a562a78dff0dba19942c28519097e0a54257420f86921daa0d9c1b3025a04cc46641b9827a06e410788cb119d050609c820e826b0c5409a8145027205344274135862a04d4497814110c90c5624c849f062a24aa24fc12d026e215224cc1351301087e10f8dae85f30be438740c588da03120fcc52903f1001e2948006837304b40dc418581060612088c52f022111ae583826a856313fc158440988d61022229c0a9023d112e0ef8030887f02b406c443785fe1bca210c5d3083f18a47364005800a000a1ddc0a504ad0e961dd83a4881732642b7440387e228ba1fbc32907f50f9e4848a11053627021edc90d142a0a6c4e243d79032203414d882087a70ed460541c383a2070a1e8c0a1071e36c21ddc23707750f2e04483c98766302a1e3c8e512ea0a6c4ad43c1878e0f0453c835714b10f1e1ac835306b629821e0c35506ba29721ddc23b10d50eae6618728874f07dc28a8219044613da1d2c9b310dd0e3e0508cf5071d05ae66480fd1c9e05aa156c02d05590e8664b81df0a1e1e6202ec11700b900262ac8008800f0be40038546872b0f4c64a4393860a37421c6c5531cf5))))) (q (q (q (ReplayFast.packedGroup 6 0x156c39188bd070a065a027c55b088a098438a83610a3a0f5439188bd009e1c3c12081eb03de07c412e823505762ada120c587182a0674120425d8e460d8427f870f03f207ac0f88197046b0d8427f86750d160e2464884c704b9013e2c3848f06c2147427f81970cea1a2c60a804f0712097417282010e09013e152870506c2147433d868b009e08d438442a589fe0a94135827b0dd6080433a8ab884c3156c45e837b07aa0f7c13042a586f2065a130c4ed150a166453e843b1c19097e17b870e8483114438c420d8b9a2042105c2e315bd079e38a83310e39069632581a4837316241b284c8801b00346754189968e174a0b5cbc917ae0fe2000c13102d600046e38ca304da0b440f384ef0b4606243ba873d0e5a04843c5849b056106262b18240800300040b5c3050e4500066d081b905c61c240f4851f05ca1f14134850105ae049415c812100021c8c0b5855b0e161c6438a871f04e201042c483650aa619043f18939041a1aa42a68189006e0a920b5c2ad07c9048602e872280030b8c000859d0e4600141fc816b024106e61728704826304c46d082e5071a1c2413487c50e0a1c2c280851b05ae00042d686eb0c661a2c59e820b03721c6a098cdc70e120bf40928ca31c1a1c6465185ad0dd61a2c22e87130a360f6461d8c9114f62ff4130825f06ba04c21c6c2e31b660b3c56f8ca305e2146c58186eb0d161c4c3e28c3a85830b040ce434d88ba0f6413d433f8b822b0a0fdc36703f50c3e1ef85c315090b6658c8e00854b0fac1f68bb2809f1a2c33a84ff071214f4027825b17c107b6152897312e211f44ba403b807607bc0f68bb28583111c1b183d907090ade1ce8dec855303ec57c427584ea0af2152c3d10a322892151c41713fd0a564fe898284f7146c350422f89f6307a114cabd0b55087e0f98229045e091410f426f8af20ada12ec51d191d090e22d86da844336dc44c8133024e24fa107c41708b20fa41c687ed0bb5060e5f2816480bb158c0a7828100ba156c34640db8d8e0f1202ec14f0ac61584001805d06ce11545df8d910e1101760a781dd046609a42b180030ac2060c06d82f3041e0174110876f0f5a1ed412e8c0e84430cfc382420f8eca0cfc3cb4183846609a42b08513060a16cc02284c10ca5036e0a7853103ba08cc289836709ee15840c18563000608cc13480db13ce278c23b845513c9036e119820f04ba105c06d876e83bb156c38f414f8ab6170c2b180030ac20aa4183814f0f0a1f043d887bf035612fc20b89cd1bee2a320a7c5c30ac60aa418381dd0346053c222844915561c620a7c561029e12f43c0414f829e1ebc5ac877c829f13f413a80030ac20a543c189ed03561e340a782210e4e134c1518cad080a2a32110c525176e12e46fb86c70546274420389c6829f1dc40a741dd83461c3a0e5c50f1b4d068e18282a8833b11740cbc6eb04d505f62328b2482db25e44a0812d1465059e391871905821c3a0adc7230e321c3c59c8712829f09a40224119920e049c4be410f8ac62fda077c40f179102fe5bb8da9063902e65368b268157157c3aa405386c60312024ca3101810116022896d000205d2022c04500021bca017cc7318150006017805312da05f4055804910ee00045a18101020e276c44f88a9009221dc029896d024a057c49e8a0b08f6281c05c83e306f60e5c0e5881e817302ac47b805312da04944f884070f96182c302827704f609f45a889df134602e4662829b136d02ae024887700a625b40008a0b015622a407a8b43032d02ae024887700a625b405e80ab0126022c4fd881f007a179c029896d000203ec29940ab8156014c077896c8157014c4b6804910ee056c42c893c8093014c4b68125010a012449e802f02320fc44548a0b1956185424085eb13f635dc40f8d2b075a118445e80638ac61c5a017ca0b00a600ba024ca0b0156014c4b68085024a22a402485f90c2e32aa024c8a900a625b4074804900a625b44548085024a32ac454805312da03a408480bf00ca018c178816680c7014c0928039115202c430a860f021e0d94031810d03de185c5a8852b075a25b43f487e71416120421589fb140e1cec40f8e6719ce142c27482d881df049465540b983fe0884673881e80c7018c50580ab80a625b40558a0107e211ec50340ab80a611fc4b6406380a625b46b985eb0c2a02140928cab1151014e505800100a628040828063079a21da031c063127a014c5008105029e23dc00080ab0062020422c8461033902ae0a788f700c624f40298a01020a000409280311a8635c4040881f13f60ecc6058c7b0bde281c30387cb0b1d018e0298a0100c627ec05588a907e211e450340ab82a221dc03189fb0766054c4f58053140204140a788f70002049407080af0062350c40f8d2b0bde17ec14c89db1a8a0ab2031c053140204140008b4a80a7053c47b8125080a02ac49e815110ee018c07e88a90f9611f4302860913f62d442f880530a5e207a029c125006a020c69583ad183a0dec02940ab829e23dc202812508fa27ec0a788f701662f6430285f9168a35644544063800211f45a589fa805f25b423f8a00800300045008ccd12da11fc5054001805e00b40bd896d015624f4505806311ee000408c83f1115203bc092848113f635dc40f853915c9018e055893d00c602e461940ab8156) (ReplayFast.packedGroup 6 0x1dc07887eb051e188c6c085fd19ee1f7a05dc02517ee00343f2800f0fea02540e780bb0fee03ce23e87fa81e300543ea80770fd60a3c0e680f31b021f7a03bc57904de0a4c2b284d680a3009400787f50a8231240c787dc804b1fec00787f5004a11f43fb4025804a1f7400781770fe90096092800f0fea00343f28495092612442a0815702aa1f6c3f787fb0fa6014411d80390fe60dbc61985ed015a171a007c00d0fca003c3fb80f10fba35b42a081bd0fb638b4092815702aa1fbc3e9823b010e00e403385ef0cb6188431580770fc2075c0e981d90fd61f7c3fe80f3004a331c3ea40f1801e1fdc3fd847b07de1fe203bc495092201da007c00f015300f43ee4077835a08dc11c87ef02c21f4a01ec47f0ff5003e00687e5003a125424980f71ada150405381bd0fb600f45fb8bb917ae100400780ad00ee1fac69a8ad50ffa1f841ae80a90fa6021c01c86c4815312547358d570fe501de3ea800f0922123c05487fd03be2f2c3ef87e104fa0a7c119823900ee1f4a054c7d50fb603c435285f91afd00f62a087db037a03dc00687e5092a12440ab81550fde1f4c043823b19de17bc315866b035a1f840eb8bcb0fd603c43fe400d801a02a401e87eb03221f7407b8d6d1ade22140de81db0ffa1f843ef81290fee03c4352861f01e60a5c3ea89b10fdd04a60948c4d0ae61ffa0c8c00d007a1fac0d08cc70faa06443fb82a9109206f40ed87db032e1f7a0c8c19100190686006803d0fd604a43fb8191890a1fe41c88b36825302a407d82a91ade22140de81db0ffa1f840c887de807b0784094400d8fea00f43ee800d031f12243fb400d807a1f740c787eb0fea007424a849301f606843fe81e3028e00c43e980a10fa200d40d880d9198e02b400687d48363124c200840d0ff61fcc68985f51a6d068607d8093003a125424981d106b606843ef81db0062318c05087d30fa231b401a80bb087e17120d0c1d10176212466387db0faa065e61280f2807b063c3f58491091e00f43fb8e07169e038c3fe81c303b61f843ef81911792331c0ab81550faa1fbc3e9827d047a0a7a0c8c491091e009405d801f0cdd00f605280f7031e1fac3fa801d092a12441ac888500621f840de81e30ffa03c435186810cbe00a42ee85d5011206b43e887d3046600f40aa8076831f07845ab87f5014a06063ee817789021fea094c0a916ad03961aa80e481e71254247827d032103c6248848f0ad207441ae84cc81cb124c247832081c707545a740bb881a1fcc00e802506a2352205ac09301221fd43f281d515f100962498491080210343f98351066d00667038d810942077c00c81811a86186c68a40238926123c1918d5106f6351c3fa401d803a1f7407187d901d21f5405a80f10fee00942498491091e331c619840107e61fcc67c87f0803b00940118493091e00742a087d901c203943ea87eb0252189c32c818e803b007401284930fb602ec3f580f301d603943fb87d50fb22f5c66387fb024a0554200840d0fa61fcc017c3b5005d02ee3ed8495092602ec3ea80ed01c202c43fb87d9032e05dc35185c5007200dc3e98d0b0fa1065e07087d901da1fdc058801d00461254249848f04ee03bc092815702aa1fbc3e980390b8e172c2f6862519de34440c882330fc205fc3ef417785661ff401280230922123c11884cc817700942498491032e19a405d87d9198e100419b80e788221fca05dc02500461254249848f01ce02cc3fb81a10176187431385c50cb200e401b87d30fa2349c1bd831f02ed068669087fe832f00940118493091e187c31480bb19921f640c7c0e706421fdc0bbc3f30fe102ee24a848f04ee0a2405d4129892a123c70786a704ee02ee0c887de80cb28640a48878800b328c22a8005190d013e5a681df08aa0ca428681a1198a352c1748011002a0ff4065802b152e016c2a883a904a2094c18080ba807700ec390804f0e3e1c5455680650e45013e0328723009e1c541ea811109fe11cc13d8b0d0dd61a2c25181cf06c2147433d83b9010e0edc19786750dce1734226822916ea359c20c84208223157c38b40658ab6158c1bd83df0e2a0f5400180650e2e118420b8a7680cb0dec01d871507aa1ccc230830e809f1c8401dc1110e2a013c032803b0252148435b8b11043a158c741412982523284286871a82530dec2b1868c8077013c38f8065009e0cfc1ea8715009e01940c781970076087424d403b8e2a148435a81771cb613fc1b083d50d6e19cc1c486bf0b9e19dc588851d0d2e0c6c18c84c3091e122c1dc848d082a107401a832b0e7a090c21a81b907da04a401d8e3c832f0d8428e84ff0e82396c2338a9d09761bac13d841b083a024433a867b0d16359c1db8c911cda132c5cc418f888a379a088c04f0e3d0196032871507aa0dec1ef859d08a21c6422d8a8480cb04441ea8715009e0b5c032871f06f60f7c0028a77082e018a088c3d50e2a013c16b806508c2018a032c71f0e46019423784750e321bcc6f5818e80cb1c7c39183610a3a13fc557827b0dd6096c0cb86750cf61a2c11983b9076e364c2938065065a1c6c25c84bf0996143458082eb0e3a00d425b81110c6a06c41a481ff176a0682027c71507aa098402785a10b6e1c8c2af8717192a157438e41978f8a1c2470881f90e1d013e222871506c214741ea804f0e36)) (q (ReplayFast.packedGroup 6 0xe2c1088cfb048e338a00fc289173d0076695888080370f740184011865200445a683f70aee072a008c0110a1e0ca46608b4d003613645538b4d0a1e0ca466083dd0062032466280f515c211542b882ef00e60f9a00dc50f065233045a68dd5003a00c4734855b065200441f88aa70a1e33046ea801d068636340cc8b4d08aa00c402c821300360cf405085bf05120a2c2598cc7008a0f9c03881fb0f89007601580c906e6016a008c50f065233045a6836707522cbc051805b0062004426c84251b4603241ff400f83b62d3a006c00d00421f740ba8125001b00343ec80270faa02bc00787f7004a2f64302800d0fb2009c29487d4801f008c00e87dd0066007c3e9800f0fe230ac1c887f908f61fea00ec033003e1f4c01687f300521f4400787f1004600343ec801d1a3e35841c887db0ff2044c3fd40338046007c3e9809d005a1fcc01487d1001a1f6401387d5015e12542498491075a1fec203833b0cd219bc33885c70c5a183401b87cb18d61f6c092814b0fba21143f78105046609240188dbd0fc1007e00687d9004e1f5405780290fa200b43f987fb01060ed400f402d80521f4400687d9004e1f54057800f0fe2125424983110ff600b41a0840100661f4c01a8149169100ce01e800f0fe20c4401487d100461fec016834108020fbc3fc800d0fb202741f0837b0066049409f84a50fb500f601487d100461fec016808b1c961f72019c0270faa00343ec87cb0c0a11ec5a887dd1a7235843ed402d801a1f6401387d5015e008c1d683bd0fa6020c00fc0350292007a014c00f0fe233540114027801e1fc41f987f7001e1fc41fa87f908ee1fea011c02700461fe2013c0270fee003c1f787f08047008c3ee84870fe9008e01387f70fea00343ec801d092a124c08280330fb602cc01e87d1006e17142fb80230fa60264018802918521f52011c00d0fb202cc09d80228053124c24a800d0fb200cc3ed80b3007a1f4401b85c70fea023c01387f7003a00b40de85d300520d6c3fe403d804e31143fb4033804e1fdc0198c450fa100ce01387f7001e1fc41f787f9001a1f641f987d5015e04143fa801d092a1244047853f01821f4c2fb8099197a17740188233037a06b463387e106b62f2c3fe402781e61fd2012c00d00a21f62011c089001e1fc400687d9003a125424985c7003e18141d683b101a21fcc2008ba0803f12542498b80801f124c247800f003e1fdc1aa8320803f003c249848f0642008c00f8021801a00843ec401f803e1f5400687d9004a1fac0838bff0afe1ffa012c01f0faa003c00687d90926123c1908e6d17ea0d5c3f9829b08021ff456887e0803f003c249848f003e1ff41ab8320803f003c249848f0642009c1a9834b0fea1fcc00f8023807a1f7200fc00d0fb2007c010c1330ff5007e00f83830fa5007e0808d6f0fca00343ec8025092a124405187d1003e1f8411c84d10359007e25a8e690afa1ffa007c00d0fb2197431485eb0c2e003c3ee801f00420d541a9835706961fdc3fa87fd0fe6008c3f280330faa00a404e80a30fa61f440978e151a5608cc11c83ad03761f82019c00d0fb2125424980af19561714092812f006639ac3e94029801a1f6408080259c9a2f2c0124023803e0d5c3fe83530fea0d543fb86590c0200343ec801d1ade040461a87d4803f003c3ee800d0fb201243fb80770faa040400f8091012602d43f287f50fc2114c011401f80ee1f5432c80490fee0074014801f0fca07340e081cf038e1fac3f087fd0fbe160456d828919c1007e00e8659005206f402487f700ee1f540808af90fea007c63187d2803f01243fb80770faa040433085e3003e02843e880351a7501de32c8601001a1f6400e8c3480a310143fd40498152003e01e800e803f1964331801d0922123c01881bd0052022404a87d30fca051c442811f03b61ff43f087eb003e1f7a01ec00d0fb20d541a983570fee1fd43fe8105014e2f2c08180258fc2008e14d87ea801f1964300800d0fb2003c6ac87d4801f197400687d9092a124c07e800f015a02dc2e287db007200dc3e987d1013231dc0ac87ef05320a743f58ad50fc1003e07e86630c4a1964065800f0fee0fc43fc80250fb600f43e880230cba17ac32c801d024a05440a987fb0fa61fbc0418e1508f200a411d87f5037a2be43f2403d84ee1254247809f1abe07fc0c987df033600c2012c2770cba198c312800d0fb21254249848f0166171401c80370fa61f4467f8c7703fe05640c987ef0fbe0a6414487ea801f003c3fd4023803a095c1dd80810fca00a40e681c70fd60a243ef400f88fa2d143fa400d801e1f5466380e7001e1f546638401001a1fc4248848f037e107c334400f801e15043ed800d0fe2125424980b1004a05543e980390b8a19740114025801e1fec07b800d0fe212445fb8401004a19a40df87f3081a1fdc23e8acb0fe9009600785410fb602c400687f1092a124c247862901ca1fdc20687f30696171c18f8039006e0dec3e98d3d0fa1003e3fd800f0fba11fc3fb87ff0ae6297a007c00f0fba00343f884930922123c20080d30ff611fc3fb8c330fe60d2c67c4015810a0f4a007c7dd001e00f43fb400f97ae1f5400687f1003a123c5738bc9081a02b402487f2801b003c3fa818100a21f6c0128bd70faa00343f280f717ee2ee400a80bb0ffa) (q (ReplayFast.packedGroup 6 0x353c5e081f70c3601646a783a70b76350415a8bbd039101665d485b300b100ee01d871280b3089c58e817f03ee329c1668bc30ac2156c2b1817509a60b4c74587271342248c54a89d30266129a02ac06511f10146194850f163e31641d4404996ee1c62023c31906ce14c45978169075100462278719002201240238455088a158c2ad85c300662c7459082d70212014436b867f19b61c5a028c59317f61c1a024c4550e4201242b1801180221c8a024c04908aa111438b83e900a21b5c33f82430e2901460388e5880931c3c22280110e0a012409086f2809307ac16e845f0216193414382c30d0e151437085968023012402385a9089e1114028801101b90146222804700a21c6c22e85551cbd014622787188093113c38c871f08ba011c2228386808f1154390403d87d21a4c36b859509ba137c5ce4011899e004201bc36b04c610945c1403586ce2d345538381074214b4008402d805a156c2d282e305ae0f0c391870500632bdc387402d8b4a0b8c1a4802d16fa0f0c019830702ea158c018403384d200be3e28044805b168427784eb16fa0f0c017802d008a1f1407f8e8f04a900b61e18b7d0b4a0b8c2d084eb09de00b4017803f06922e5c1348b3704f2096414a871106fa0fcc2bd8290805f00bc0ba4031807e2bcc07f402f878616845be802d0b4a0b8c6668e1f1a8e13b421d8e0d149a2a0410287570ebd00b62d084eb0b6900ae0a881748053162c142402785ee0a8200ac12d002900961c981a2803b02340354019842a05a200bc38f10f9003e22e85d080170064007800b1212005c45982df005900660078a3f148611f451e8019069e009c7374019801e28fc521847d147a00645b58477148211fc4bf800b05be00741d683bd077e28ec209802506720ccc2548a390722036a012c00b1212005c45980af01c2156200ec0171166002c4848d61185e251200cc00f147e002c16f8909002e22cc05780e1024a33cc5ec400f8016242400b88b3015e0384060801d147a290c0058909004a251409f802b090225fc0148105002e22cc2fb85fd0c061f2c2008463084e0064007855b0e9100ae0058909148600944a2813f003a28f400b88b3015e0384240897f020a03045fa85f70bfa10042f584270032284414c829b146e27040ac80e307922202014c105001624245218025128a04fc00e8a3d002e22cc13b83a30c1617f4200842700320a3a012c0171166002c484801d147a0094521848112fe054c51b8105024a02bc07080c117fe17f414c801914210096521801d147a0094240897e804b34cc521801d147a002c4848017116602bc07088811bb602241d9848108f225fc5208105158e05e44148bc7014a00d469585ef0bda0fbc2fd8b511472030c02a835306fe09dc19282088033002c48480171166038435d8581008a291404a835b008d003e13b800b1212005c45980e114222d840078045012a07342ec8d4d06b628e400c8a44803b00746b8897e803b00a44a2802519a220a40058909002e22cc05780e1024e03045f585f706f617ac00e4025948200944bf847b148500966408a41005225140058909002e22cc070802b146e05644408a43007210ac42e8bdf14761004012402b814e0414005890900562b5414e89c08057002c4848299142100a601580a70052100400b88b3001624240bc812517e900b66ed8bf4805700a420080171166002c484802b17e9007666783df1d1e20a41d6801c805725fc00589090266290a014c017005235c4521897f1166002c48485a5167635dc1ef8e8f10520eb44408805187100a66b880291aee20a4521800b1212005c45980af01c225fc015802d026628ec22c8461018217dc2f58d2b11020ef41f1844f0e5d00b64bf800b121204cc00b839f116500ae4bf800b121204cc00b88b3015e101c1cc8cde8053290c0058909148200a451d84070e6a1124226873116ee1e7a014ca41002e009423d897e804b21fc6264021813e010c64f4017804228fc521802308fa005a010c3f11482008451e8479148500865a28022802f2d1451e400b801625fc521847b148211fc51f802501f60fc445980e914be008442480d9128a005c2bb857b1a2e346c5228a110bfa151c51d4025881e28fc005897f08fe290a010c08b004220a2011c97f148611ec23f8a4107e228fa005c00b147e008c51e847d1485008e5a28173128a002c51f88b301da02c401280c10bf6008a013c3bd1475008e0b9894501ee290c5658cd1024a055441480231101009651f8a4308ee2902011c0390bde18447388d2a801703dc01180250016034c565400b804a35b40538541128a008c206840101ee290c06a815502ae220451b8563004e002c45983f1148210f42158e35146e290c508802b110a00a2015c499093604540d78b188017220401c8125014e28ec01580450476021c033800b0bde0d442fd8a450206077c5088cf7134d00ae0f08885142200a614b89c08017220401c81bd00d200bc2f7800b0bae03ac50881e503c2075c52283a50c5e2702012c541128a008c2068a3b0802290c51e80ef024a055444089b5147211e41f78a40804703dc06c8bc901ae25140118829006e02b4521812502aa22040418024804f290c1d683b51c5228ea012c71708c211642a44023813e03dc0bd4021812602440428a3d13be22046938cff0a2e) (ReplayFast.packedGroup 6 0x4c0848049078611141f48ba519b61a1c376800100ee010c34486570026042403b86ab0f3500060158019000214542ba85a2803301cc00c80090e16331c03540198092007c00e80190056004c027820b00b2060a00fc0190026013c6e8811c8033145401585a700ee007c00c804d051e012200cc073002600ac027801f1d16145400085a7043e0074119856703fe091410c824d0032327c00486f30a8621ec31b8762803f1454000802b0b4e087c2d1801d002601dc039804f02ba007c12285350432092c00c857300a1007e009804f06021454000802b0b4637c405b801f0091007600e802b85ce012200ec049009e004c0ba8153075600ac66681f315de015c5764013803a01cc03e8ccd00ee000428a81ff0e2e002438583c305ce1eac033849d00de351c0418be10e120be42b98571003e15d418481b501fa0fd466381c502f60f04040809907b60f5c00984190311020e666800119fa1eec155806a80df0024037401d80fa05d4172826d0602007203ec00900f9006628a873b0a6a006203ec70b00021eac2ba82e70a2a0f0c22a81951b6601cc03580c7198e00ec03b82d9061201960b2806480ef000426d804880030004039804f0d19000638f800100df01bc385401d988e0072039c0490ac6157c705406f88aa0f0a036cb770075019e1738c4704ca1aec02bc0fd051d013e5bb828100750126004870a803f15d414740138026007a01bc44f006d00d62db8066804f0bdc6c58aa115450026000871f001210a401380490075009e1408009801201bc3918719088a146c22a87131d0a016c1b1871b033a2e743458717045e2e12004c71900de1c8c13b8009009e38342898ca3004e384409887050212157c38b84e3018a1a541af83651bae1c5429680350e3a12b438d402799460b5c037872308ba161c13b870f004e0ba41398007085a1c240118c750dc6377c38a84e10d6a2d4c03b8ca4809f1c64027870f04e601bc391845d0a3609dc01185af0dce193c03682bd09ce2e74088404f801201bc39187190262042402b402785ae1c8c013870e80131bcc03787230e32117413b80731c1a328c16b81671c221c14138826b009e002438d404f99462a9c05f804f061901ce03981750de601f42af816a80e701bc391871902120474708807300af015c08840738e0a18c408e806f0e461c6422e82771c1a328c18e82c70e36069c0c58437135101be0ee80018aa601bc03980850e1e376401287190e2a00ec22d8365000204242b18717082e32d43418082804b009402e4085810a1c5c20b8273057209dc2a980870e2a00ec35c845501061c6c03686cb0c7a2d6a043c5670b1609dc14082af0082083c38c40858ac601ce13b85670e4601042a980730e32117472e86e90cca15bc20a8b8b09720abc2e086cc80e7159c1a4806f0ace045c146406f80de158c039806f0006159c3798277055e1c5c20b8465145501ce2b380728107285c2b58077991a1c6a037c7230de611a413b806f0e1e10dc1398aa30dce193c03b815b1c2e059a03bc451050601b415f407384ee0102037c56704ee010403786f308d2154c2b3851b0b561ba431f86650ade105438c845100e501be28d82a70aa639dc37486430c7e1bcc23480df0972159c214817504ee01bc03b84550e260d8c15784370c8e2f9c08480cd044101de15385530cca15bc20a863f0ace01ce6f382d707f202f46da406f8ace11147088de705ae38343828b4d04fe1c6a036c2d7187e2492035c2e7051d002e038800a80d323e44b781331431019e01682c880cb04f43794061987a046a02fc01108ad01460f680510d3a272c14d891880a30184028404d86162ebc16580b7009a10e427b405b8a360b0202cc0b7051d01461e38489092d004e0098935047a214a00dc05100362c7a022c46108b21cba021c787162e2a8c3c084630aca1df2005c2ed0015008e12f872280431f24391401f802624ea00ec1f705a6005c04f80431752005c04f815302e204146f781f70bfe36fc010828f07ee008a00bc01d003e366c65c8c49003a007c6cd8175074e07dc30d8059002e16fc3798045012e15dc747888d00be2b3a00fc05b003a005c02c801f08461cda00fc017003a007c02c81f7074e019402d861b044e07fc2bd85bf008a049430c8a2f039a126c1d68aff02fe273c03688911d1e01bc540844b062501960fb861b074e115a00fc01f00b707dc1d3861b00b216fc11f401f80b202ac00b401d803a2ea400f8059074e16fc0e44023978e069200fc1f71c8a0b4a00ec017003a007c2c18059074e16fa00fc1f7194e089c6a7861b0446086404d801f07f5007600b8ca7044e077c2ae84d4802f016402d81f7059a0b4c0328023002e0bc411684f9044e061c1d38ca70b7601140338175003a16ec3918469133d019e0e6809103ee0b341788067160a1c8a033c71b0dd61a6413b816f0f8213cc2628502803b1d443a584e50e9d005e1d3822715be05740a9815f00ce16ec0228761002e01a440d801d11dd01a611c87088047016c032828f03ee0b4c1668059074e089c034815302be019c2dd802310fa26f40228207104901a602d8065051e07dc16682f100b20e9c6538bd70b76011403481410e461d2c608874e80d3095c6c78e05145214dc51a4065994e089c0c3806480cf2b7c0bf40658e3e1c6c0208c8480b7)))) (q (q (ReplayFast.packedGroup 6 0x5c72080230441005e00a86f3001a004c66482af008205d443d4015801a004c66482af0082016c15c81250002005c00a815301fa032c056804f128221f44818039021a184430986070be200d45148d71145a10145ec401580b600040068013055e010400a4017801a016c0008013055e01040ac8015809e25e423f847b080628b2009c2f1001a0abc020805b0e16007400083010e12004c0ac80510e46147c4bc871f0aa611fc2054013803a016c00b800d055e010400081250572013c4a088af10fa02c401c810d0c2617c400a81570db2004a00ac87d1282058c4bc847f002a28b45f78a20803b1bcc00b800d055e01040ba805102d9005e00b815f0045005e0068053055e010402d81ff002e04946cd800102a6126c02783ad12f2007443e818508f628a4412803b145d005e379800d00a60abc02081f702ea21ec62481ed007a005c0288028807b00f4025405b801a0abc02080511465008e1638c7700450036170819f03ee0b3400082f10e3e003439184e50e35011e0288041056d01163938a3480870004016403d80c235dc6d5403b872e00aa017c0030ac60124387870b05b61c8a005c03b001609a4016802e80171bcc180800a80770004005c00b006f2384001403582860f2a018c46514a1006e3228aa703322d340ef80c701920da400d402992f228cc0b681371a0e21f2012c2d7059d008e6838016803b28cc24089788007000c38b400d89fa13ec018400788da00f2001c0030e1e0124391800d0e12001c2848704800f000c3918463001a1c24387804900061c8c5f886e70c9e1af438585cd05e6007438c8023175a1c6c57d85250972012438785450a9e001c38f858d006e3a145844023888a007438c800d0e121c3c02480030e4611343898ab102121b0200ec00d0e121c3c02480030e462fc4373864f0d7a1c2c2e68b11157e1c4c5548e190e350036001872300921004387801d0e321cdc1f48df308d61ba437387130b9a356c385800d15521c6c247855500510036001801d0e321c8c6f986e70b9a193c375851b08021cdc024870f004e0134382803d001a10bc2c8401d80061c8c024802d00da002c70d853506e2314464d86e70e261c6c2e68b7480132ddc38940038ab6002437984650802000c0288af50e3d002600487150012012438784fd00762ddc38c801d19261554013805b15521c6a00ec4fd0a0a018a000c01d0b0a00d42b0855b0ac6077400080231bb20c140128045073a0abc020870b041e1ce43978347143d008e01a81dd082e158c00180668003000401a81dd082e00742b08563004637640128807005601141a381e714dd008e2b0855b0ac61bcc0338465019e34fc5e4892111fe16cc0208713121e113414b802311da0fc40d44001806a077420b801d0ac60004379806717922ddc00888070045000601a801d0ab637640128807000201140288a9080471194659401d806a15842ad85630046011c001841700ce3764012801d0a46010a033c5630de611940678a8b123216cc0878b1b0256253201ac0350ac6156c3d785610f5a01643be84bf09fa37d419a81ab0d3e12bc3688483068900d62b1803480bf2e1438b405d836604644a140018002017a02dc001079d016600080b880af000430c4053800238fa028c0010b85013e00085b8809b0004176404980021c82023c0010e85010e00087a6806b00043d8403180021cfa016c0010b7d00ae0008456804f0004038402380021f0200fc00105dd007600087b6803316cc09a400b8002002a004c001029d0016002855d0abe110435787170e461c5438e83950e2500160008db300bd000600280010e09001600480050e2e158c39140098b52001438b80090e16006400e88d90059006600c845d04d61bac33a851b0a02161c1b1805b07b20d34701871b04023052009c0b116be0302002c401009e004c004870b000a1c8c70d86e716223a0c3898ca305c6008a002c01f00121c2c2008001009e16dc38f868d082e144c00880050e36362464e80470e29007e027871900121c2c00982f1000200b465784450e1e007c2b0871d0ab61c7c20b84090e2a017417a401f80121c2c00982f1195e008a009c04f0e32004c0138401009e007c389868d0d621a1c559855b0e45009e000870500121c2c0f581e90e1e1c241718b86803f000438280090e16328c16b82e30e1e00c413a87230ca2199457880050b6e1c6c3b4871e80270004009846300322acc34386b100121c2c38287130a2600446518bb505ae009c387401d800200443894019809e1c62009c04f0e32004c391845908020004004870b00320c1418182e30de603e406782690f8a23d200cc00107d21164027882d00ba0c1c38a87090032111412186850d3e12c418a40198802000401a82690f8a1c7c00182a28027013c00987231c1a16cc578401380260fa422c84330d12195c000870f058a1c12009c01900261c2200cc3030e45004e1f4845908661a1400082330f8a09a40098723000208cc13487c50a3e100402e86f300121c2c38282e301f2033c28081e919461f5c17d87128027000450180110075000600082e51946004c084807700e6013c38987170e32014c391400180ee0004039801300321e4c084877d0d821eca00cc0770002013c0098109003200743bf86c10f71007600c804f0f2900660008077040a) (q (ReplayFast.packedGroup 4 0x4c5eb8005005605d400a4017800200b401f401587f60e4402181c880271bcc0ba801300a21f32009c0130abe000a009c6f302ea000401687cc800b110c00a817500260dc43798017000a01e409a80190615005e0ba801306e213c427683750de601940c68c770a2201fc1248017003a2c84016401d86ee13d4276802f009a08ac0fa828b1809005e02e8cb917c2009a00ac55f0ac605d40278013802603bc3e686f28027048c0e44005887a03bc1b88cb9002a000400281750b7a004c0e44015997210f4077837106d600542af8e1317ee000460e8e310391005665c800d003d004e1b583de801b003402082af0026000400b801d00b60054000800d002632ec09282af008207fc119805110fa3954412802109361e9463a8267184d008600680410026007402882af002a049411981ff10fa395441281f717f207f410d822515de0db412781d9036e011200bc021002d007602d80150002004c65d801d004201d424d4017809e286a00ac013001a0abc020805b0de6005c0ba8014802f07dc02d800d00820abc00980170de615b400e81450272249c1938059009e25e200ec00d0026011a00bc6f3002e00740118db910f1008e0a6813910bd00762a082d4802f01540a6814b108d00560348139093d004e00682af0082004c66480150de6) (ReplayFast.packedGroup 3 0x4413586e70b9a00140048a0f0e1603e40be400980ae11340044005858e0012008c00b0032000a006c00b0006000439186f3002a0bfc018400b8abe007400b804900161bcc238846b0a36004c00687050b561bac37385cd154a1c2c21b871f0e26141c008801b04061c6a00ec01300330004391400b802600043918013024a00340248015001600cc5c382d70e3e153c2838bc50dbe1b7434f86651bf62e12007c449001d005e00b87188027004c1a44017809210040368aab00be11142278e850e26085c2af871e802b00b400080368027158c0008002800b0014001855f0ac60d22002c01301de05d400b801301de))) (q (ReplayFast.packedGroup 2 0x146c003839d0e16002418b81170dce009410640098016000c003839d0e16155c38b80010e461c6402b8430800f002c38b800300021c8c002801500662e1c6d082d71bca042438c873708d6001c2718713088a1b5c0044005800a0122004c81116c61c2c00d871a800b002c38b86f30016000c00a8465001a) (q (ReplayFast.packedGroup 1 0x246d98b910212003c38c4009800a002c001800705e20c043848de30dce1734024870b141e204422282d700f6015a003c049000a002c00180010e46) (ReplayFast.packedGroup 0 0x2c00180010e4601240058003002a001400383010066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19098 : (runProg 6 (evenMask 217) (s19098,get4 s19098 0) p19098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h64 h78 h91 h96 h100 h106 h111 h112 h120 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u2 := (R (R (R (R Z3997 u14 14) u32 32) u78 78) u96 96)
  have u66 := (R (R (R (R Z3998 u14 14) u32 32) u78 78) u96 96)
  have u3 := (R (R (R (R Z3999 u14 14) u32 32) u78 78) u96 96)
  have u67 := (R (R (R (R Z4000 u14 14) u32 32) u78 78) u96 96)
  have u27 := (R (R (R (R (R Z4800 u14 14) u32 32) u78 78) u91 91) u96 96)
  have u48 := (R (R (R (R (R Z4831 u14 14) u32 32) u78 78) u96 96) u112 112)
  have u56 := (R (R (R (R (R Z4834 u14 14) u32 32) u78 78) u96 96) u120 120)
  have good : Claims4 f s19098 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z6716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1079,(R Z7681 u64 64),Z1079,Z1079⟩,Z2189,Z3420⟩,⟨⟨Z334,(R Z7000 u64 64),Z334,Z334⟩,⟨Z1310,(R Z7839 u64 64),Z1310,Z1310⟩,(R u48 Z2463 48),Z3735⟩,⟨⟨(R u68 Z587 68),Z7246,(R u68 Z587 68),(R u68 Z587 68)⟩,Z1593,(R u56 (R u53 Z2757 53) 56),(R (R Z4749 u14 14) u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z7458 u111 111),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1939,Z3098,(R (R Z5242 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z6830,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1119,(R Z7717 u64 64),Z1119,Z1119⟩,(R u106 Z2272 106),Z3491⟩,⟨⟨(R u68 Z372 68),Z7076,(R u68 Z372 68),(R u68 Z372 68)⟩,(R (R u27 Z1364 27) u59 59),Z2602,Z3792⟩,⟨⟨(R Z650 u78 78),(R (R Z7291 u64 64) u111 111),(R Z650 u78 78),(R Z650 u78 78)⟩,(R (R Z1736 u2 2) u42 42),(R u53 Z2817 53),(R (R (R (R Z4836 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R Z911 u66 66),(R Z7488 u64 64),(R Z911 u66 66),(R Z911 u66 66)⟩,Z1971,(R (R Z3205 u122 122) u125 125),(R (R Z5599 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6901,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1161,(R Z7765 u64 64),Z1161,Z1161⟩,(R (R Z2346 u105 105) u125 125),Z3568⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),(R Z7169 u64 64),(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,Z1471,(R u56 Z2672 56),Z3833⟩,⟨⟨Z719,(R Z7352 u64 64),Z719,Z719⟩,(R (R Z1813 u67 67) u100 100),(R (R u56 Z2885 56) u64 64),(R (R Z4893 u14 14) u78 78)⟩,⟨⟨(R u4 Z976 4),(R Z7596 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2016,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R Z5650 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z6937,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨(R u56 Z1192 56),Z7810,(R u56 Z1192 56),(R u56 Z1192 56)⟩,(R u48 Z2406 48),Z3635⟩,⟨⟨(R u4 Z548 4),Z7196,(R u4 Z548 4),(R u4 Z548 4)⟩,Z1531,(R u53 Z2725 53),Z3878⟩,⟨⟨Z748,Z7423,Z748,Z748⟩,(R u53 Z1874 53),(R u123 (R u121 Z3036 121) 123),Z5045⟩,⟨⟨(R u68 Z1013 68),Z7654,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R (R Z2078 u100 100) u112 112),Z3373,Z6409⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6730 u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1093,(R Z7685 u111 111),Z1093,Z1093⟩,(R Z2210 u59 59),Z3427⟩,⟨⟨(R u4 Z341 4),(R Z7021 u64 64),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1328,(R Z7845 u64 64),Z1328,Z1328⟩,(R u48 Z2472 48),Z3741⟩,⟨⟨Z599,(R Z7256 u64 64),Z599,Z599⟩,(R (R Z1601 u91 91) u96 96),(R u53 Z2762 53),(R (R (R (R Z4771 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z869,Z7468,Z869,Z869⟩,Z1948,(R u57 (R u53 Z3122 53) 57),Z5247⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R Z6847 u64 64),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1124,(R Z7722 u64 64),Z1124,Z1124⟩,Z2295,Z3498⟩,⟨⟨(R u68 Z379 68),(R Z7117 u64 64),(R u68 Z379 68),(R u68 Z379 68)⟩,(R Z1420 u32 32),Z2613,Z3799⟩,⟨⟨Z707,Z7297,Z707,Z707⟩,(R u106 Z1755 106),(R u53 Z2821 53),(R (R Z4844 u14 14) u78 78)⟩,⟨⟨(R Z916 u66 66),(R Z7536 u111 111),(R Z916 u66 66),(R Z916 u66 66)⟩,Z1975,Z3211,(R (R Z5607 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6908,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1172,(R Z7788 u111 111),Z1172,Z1172⟩,(R u48 Z2351 48),Z3585⟩,⟨⟨(R u106 Z482 106),Z7176,(R u106 Z482 106),(R u106 Z482 106)⟩,Z1481,(R u56 Z2683 56),Z3858⟩,⟨⟨Z723,(R Z7385 u111 111),Z723,Z723⟩,(R Z1817 u67 67),(R u57 Z2927 57),Z4951⟩,⟨⟨(R u4 Z984 4),(R Z7620 u111 111),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2026,Z3323,Z5724⟩⟩,⟨⟨⟨(R Z303 u3 3),(R Z6945 u64 64),(R Z303 u3 3),(R Z303 u3 3)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z7820 u111 111),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,(R u48 Z2411 48),Z3644⟩,⟨⟨(R u4 Z557 4),(R Z7201 u64 64),(R u4 Z557 4),(R u4 Z557 4)⟩,(R (R Z1547 u78 78) u96 96),(R u53 Z2736 53),Z3883⟩,⟨⟨(R Z756 u111 111),(R Z7431 u111 111),(R Z756 u111 111),(R Z756 u111 111)⟩,(R u117 Z1903 117),Z3072,(R (R Z5116 u32 32) u96 96)⟩,⟨⟨(R u53 Z1027 53),Z7658,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u57 Z2095 57),Z3380,(R Z6491 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6787,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,(R Z7696 u64 64),Z1105,Z1105⟩,(R u123 Z2235 123),Z3445⟩,⟨⟨(R u4 Z351 4),(R Z7033 u64 64),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R Z7850 u64 64) u111 111),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,(R u57 (R u53 Z2518 53) 57),Z3761⟩,⟨⟨Z638,(R Z7264 u64 64),Z638,Z638⟩,(R u65 Z1689 65),(R u117 Z2786 117),(R (R Z4814 u14 14) u78 78)⟩,⟨⟨(R Z888 u2 2),(R Z7478 u64 64),(R Z888 u2 2),(R Z888 u2 2)⟩,Z1961,(R Z3180 u64 64),Z5384⟩⟩,⟨⟨⟨(R (R u68 (R (R Z174 u66 66) u67 67) 68) u100 100),Z6872,(R (R u68 (R (R Z174 u66 66) u67 67) 68) u100 100),(R (R u68 (R (R Z174 u66 66) u67 67) 68) u100 100)⟩,⟨Z1128,(R Z7730 u111 111),Z1128,Z1128⟩,Z2316,Z3527⟩,⟨⟨(R u1 Z392 1),Z7135,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1443 u91 91) u96 96),(R Z2639 u59 59),Z3806⟩,⟨⟨Z711,Z7305,Z711,Z711⟩,Z1782,(R u117 Z2846 117),(R (R Z4868 u14 14) u78 78)⟩,⟨⟨Z950,Z7567,Z950,Z950⟩,Z1984,(R Z3235 u64 64),(R (R Z5623 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z6919,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1177,(R (R Z7795 u64 64) u111 111),Z1177,Z1177⟩,(R u106 Z2380 106),Z3593⟩,⟨⟨(R Z515 u3 3),Z7182,(R Z515 u3 3),(R Z515 u3 3)⟩,(R Z1497 u125 125),Z2707,Z3862⟩,⟨⟨Z733,(R Z7394 u64 64),Z733,Z733⟩,(R u4 Z1828 4),(R u57 Z2948 57),(R (R Z4990 u32 32) u96 96)⟩,⟨⟨(R u4 Z990 4),(R (R Z7631 u64 64) u111 111),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2030,Z3341,Z5989⟩⟩,⟨⟨⟨Z322,Z6976,Z322,Z322⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z7829 u64 64),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2417,Z3651⟩,⟨⟨(R u4 Z564 4),Z7227,(R u4 Z564 4),(R u4 Z564 4)⟩,Z1553,(R u117 Z2744 117),(R (R Z4735 u14 14) u78 78)⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z7438,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R u117 Z1911 117),(R u123 Z3083 123),(R (R Z5124 u32 32) u96 96)⟩,⟨⟨(R u53 Z1043 53),(R Z7672 u64 64),(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R u106 Z2175 106),Z3386,Z6537⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6809,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1113,(R Z7702 u111 111),Z1113,Z1113⟩,(R u48 Z2249 48),Z3471⟩,⟨⟨(R u68 Z365 68),Z7042,(R u68 Z365 68),(R u68 Z365 68)⟩,(R u27 Z1347 27),Z2576,Z3780⟩,⟨⟨(R Z646 u78 78),(R Z7284 u111 111),(R Z646 u78 78),(R Z646 u78 78)⟩,Z1712,(R u56 (R u53 Z2807 53) 56),(R (R (R (R Z4830 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z899,Z7484,Z899,Z899⟩,Z1966,Z3198,(R (R Z5518 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z6881 u111 111),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1135,(R Z7747 u64 64),Z1135,Z1135⟩,Z2330,Z3548⟩,⟨⟨(R u65 Z424 65),(R Z7157 u64 64),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1447,Z2666,Z3828⟩,⟨⟨Z715,Z7332,Z715,Z715⟩,(R Z1790 u3 3),(R (R u56 Z2880 56) u64 64),(R (R Z4878 u14 14) u78 78)⟩,⟨⟨(R (R Z968 u67 67) u91 91),Z7582,(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,Z2001,(R (R Z3311 u112 112) u120 120),(R (R Z5631 u32 32) u96 96)⟩⟩,⟨⟨⟨Z258,Z6930,Z258,Z258⟩,⟨Z1181,Z7803,Z1181,Z1181⟩,(R u48 Z2402 48),Z3613⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z7190,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,Z1505,(R (R Z2717 u100 100) u120 120),Z3874⟩,⟨⟨Z739,Z7409,Z739,Z739⟩,(R u4 Z1836 4),(R u57 Z2955 57),Z5030⟩,⟨⟨(R u68 Z1006 68),Z7641,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u56 (R u48 Z2044 48) 56),Z3355,Z6193⟩⟩,⟨⟨⟨(R Z329 u67 67),Z6983,(R Z329 u67 67),(R Z329 u67 67)⟩,⟨Z1299,Z7835,Z1299,Z1299⟩,(R u48 Z2456 48),Z3683⟩,⟨⟨(R u68 Z580 68),Z7239,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1568,Z2753,(R (R Z4743 u14 14) u78 78)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z7443 u64 64),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,Z1919,(R u123 Z3087 123),(R (R Z5235 u32 32) u96 96)⟩,⟨⟨(R u117 Z1062 117),Z7676,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R (R u106 (R Z2185 u105 105) 106) u122 122),Z3413,Z6553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6719,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1087,(R Z7682 u111 111),Z1087,Z1087⟩,Z2191,Z3422⟩,⟨⟨(R u4 Z335 4),(R Z7006 u111 111),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1311,(R Z7840 u111 111),Z1311,Z1311⟩,(R u48 Z2465 48),Z3737⟩,⟨⟨(R u68 Z589 68),(R Z7247 u64 64),(R u68 Z589 68),(R u68 Z589 68)⟩,Z1594,(R u53 Z2758 53),(R (R Z4750 u14 14) u78 78)⟩,⟨⟨(R u65 Z849 65),(R Z7460 u64 64),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1942,(R Z3104 u122 122),(R (R Z5244 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z6833,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1120,Z7718,Z1120,Z1120⟩,Z2278,Z3493⟩,⟨⟨(R u68 Z373 68),Z7080,(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R u27 Z1367 27) u59 59),(R (R Z2607 u113 113) u122 122),Z3793⟩,⟨⟨Z651,(R Z7292 u64 64),Z651,Z651⟩,(R (R Z1737 u2 2) u42 42),(R u53 Z2818 53),(R (R (R (R Z4837 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R Z913 u66 66),(R Z7511 u64 64),(R Z913 u66 66),(R Z913 u66 66)⟩,Z1972,(R (R Z3206 u122 122) u125 125),(R (R Z5600 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6902,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1163,(R (R Z7767 u64 64) u111 111),Z1163,Z1163⟩,(R (R (R Z2347 u105 105) u111 111) u125 125),Z3575⟩,⟨⟨(R (R Z464 u2 2) u42 42),(R (R Z7171 u64 64) u111 111),(R (R Z464 u2 2) u42 42),(R (R Z464 u2 2) u42 42)⟩,Z1472,(R u56 Z2677 56),Z3837⟩,⟨⟨Z720,(R Z7359 u111 111),Z720,Z720⟩,(R (R Z1814 u67 67) u100 100),(R u57 Z2917 57),(R (R Z4896 u14 14) u78 78)⟩,⟨⟨(R u4 Z978 4),Z7599,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2022,(R (R (R Z3316 u96 96) u112 112) u120 120),Z5657⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z6940,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨(R Z1203 u32 32),(R Z7814 u64 64),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u48 Z2407 48),Z3639⟩,⟨⟨(R u4 Z551 4),Z7198,(R u4 Z551 4),(R u4 Z551 4)⟩,Z1533,(R u53 Z2728 53),Z3880⟩,⟨⟨(R Z753 u111 111),Z7428,(R Z753 u111 111),(R Z753 u111 111)⟩,(R u53 Z1879 53),(R u123 (R u121 Z3037 121) 123),Z5048⟩,⟨⟨(R u68 Z1015 68),Z7655,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R (R Z2079 u100 100) u120 120),Z3375,Z6449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6747 u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1098,(R (R Z7686 u64 64) u111 111),Z1098,Z1098⟩,(R u123 Z2223 123),Z3428⟩,⟨⟨(R u4 Z345 4),Z7023,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1331,(R (R Z7847 u64 64) u111 111),Z1331,Z1331⟩,(R (R u48 Z2475 48) u64 64),Z3756⟩,⟨⟨Z615,Z7259,Z615,Z615⟩,(R (R Z1602 u91 91) u96 96),(R u53 Z2763 53),(R (R (R (R Z4786 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z882,Z7472,Z882,Z882⟩,Z1954,(R u57 (R u53 Z3123 53) 57),Z5267⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z6855 u64 64),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1125,(R Z7724 u111 111),Z1125,Z1125⟩,Z2299,Z3501⟩,⟨⟨Z384,Z7122,Z384,Z384⟩,Z1436,Z2623,Z3800⟩,⟨⟨Z708,Z7298,Z708,Z708⟩,(R (R Z1761 u66 66) u100 100),(R u53 Z2822 53),(R (R Z4846 u14 14) u78 78)⟩,⟨⟨(R u27 Z935 27),Z7555,(R u27 Z935 27),(R u27 Z935 27)⟩,Z1976,(R (R Z3232 u59 59) u64 64),(R (R Z5617 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z6914 u111 111),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1173,Z7792,Z1173,Z1173⟩,Z2356,Z3586⟩,⟨⟨(R (R Z487 u66 66) u78 78),Z7177,(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,Z1487,(R u56 Z2684 56),Z3859⟩,⟨⟨Z724,(R Z7387 u64 64),Z724,Z724⟩,(R u4 Z1822 4),(R u57 Z2928 57),(R (R Z4985 u32 32) u96 96)⟩,⟨⟨(R u4 Z986 4),(R Z7624 u111 111),(R u4 Z986 4),(R u4 Z986 4)⟩,(R Z2027 u111 111),Z3325,Z5731⟩⟩,⟨⟨⟨(R Z304 u3 3),Z6961,(R Z304 u3 3),(R Z304 u3 3)⟩,⟨(R (R Z1232 u96 96) u120 120),Z7821,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2412,Z3645⟩,⟨⟨(R u4 Z560 4),Z7221,(R u4 Z560 4),(R u4 Z560 4)⟩,(R (R Z1549 u78 78) u96 96),(R u117 Z2737 117),Z3884⟩,⟨⟨(R Z757 u111 111),Z7432,(R Z757 u111 111),(R Z757 u111 111)⟩,(R u117 Z1905 117),(R (R Z3073 u59 59) u64 64),(R (R Z5118 u32 32) u96 96)⟩,⟨⟨(R u53 Z1032 53),(R Z7659 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u57 Z2100 57),Z3382,Z6493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6791,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,Z7699,Z1107,Z1107⟩,(R (R Z2237 u105 105) u111 111),Z3446⟩,⟨⟨(R u4 Z352 4),(R (R Z7035 u64 64) u111 111),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z7851 u64 64),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,(R u57 (R u53 Z2524 53) 57),Z3762⟩,⟨⟨Z639,Z7272,Z639,Z639⟩,(R u65 Z1692 65),(R u117 Z2787 117),(R (R (R (R Z4826 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R Z889 u2 2),(R Z7480 u111 111),(R Z889 u2 2),(R Z889 u2 2)⟩,Z1962,(R Z3181 u64 64),(R (R Z5512 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,(R Z6873 u64 64),Z175,Z175⟩,⟨Z1129,(R (R Z7731 u64 64) u111 111),Z1129,Z1129⟩,Z2318,Z3531⟩,⟨⟨(R u1 Z398 1),(R Z7136 u64 64),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1444 u91 91),(R u123 Z2648 123),Z3823⟩,⟨⟨Z712,(R Z7306 u64 64),Z712,Z712⟩,(R Z1787 u3 3),(R u117 Z2847 117),(R (R Z4873 u14 14) u78 78)⟩,⟨⟨Z956,Z7568,Z956,Z956⟩,Z1986,(R u123 Z3244 123),(R (R Z5624 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z6920,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1178,(R Z7796 u64 64),Z1178,Z1178⟩,Z2382,Z3594⟩,⟨⟨Z532,Z7184,Z532,Z532⟩,(R (R Z1498 u89 89) u125 125),(R (R Z2713 u100 100) u120 120),Z3866⟩,⟨⟨Z734,(R (R Z7396 u64 64) u111 111),Z734,Z734⟩,(R u4 Z1831 4),(R u57 Z2950 57),Z4991⟩,⟨⟨(R u68 Z999 68),(R Z7632 u64 64),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u48 Z2032 48),Z3351,Z6061⟩⟩,⟨⟨⟨Z323,(R Z6979 u111 111),Z323,Z323⟩,⟨(R u57 Z1242 57),(R (R Z7831 u64 64) u111 111),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2418,Z3672⟩,⟨⟨(R u4 Z566 4),Z7232,(R u4 Z566 4),(R u4 Z566 4)⟩,(R u27 Z1564 27),(R u117 Z2745 117),(R (R (R (R Z4738 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z7439,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,(R u117 Z1913 117),(R u123 Z3084 123),(R (R Z5125 u32 32) u96 96)⟩,⟨⟨(R u117 Z1053 117),Z7673,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u106 Z2177 106),Z3388,Z6541⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z6817 u64 64),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1116,(R Z7704 u64 64),Z1116,Z1116⟩,(R u48 Z2259 48),Z3472⟩,⟨⟨(R u68 Z366 68),(R Z7052 u64 64),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u27 Z1349 27),Z2581,Z3784⟩,⟨⟨(R Z647 u78 78),(R Z7287 u111 111),(R Z647 u78 78),(R Z647 u78 78)⟩,Z1718,(R u56 (R u53 Z2808 53) 56),(R (R (R (R Z4832 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z901,(R Z7485 u64 64),Z901,Z901⟩,Z1968,Z3199,(R (R Z5520 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R Z6882 u64 64) u111 111),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1137,(R Z7753 u64 64),Z1137,Z1137⟩,(R (R (R Z2342 u105 105) u111 111) u125 125),Z3550⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z7160 u111 111),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1449,(R u56 Z2667 56),Z3829⟩,⟨⟨Z716,Z7334,Z716,Z716⟩,(R Z1791 u3 3),(R (R u56 Z2881 56) u64 64),(R (R Z4881 u14 14) u78 78)⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z7586,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,Z2007,(R (R Z3312 u96 96) u120 120),(R (R Z5638 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),(R Z6931 u64 64),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1182,(R Z7805 u111 111),Z1182,Z1182⟩,(R u48 Z2403 48),Z3620⟩,⟨⟨(R (R Z544 u67 67) u91 91),Z7191,(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,Z1507,(R (R Z2718 u100 100) u120 120),Z3875⟩,⟨⟨Z742,(R Z7420 u111 111),Z742,Z742⟩,(R u4 Z1837 4),(R u123 (R u121 Z3026 121) 123),Z5035⟩,⟨⟨(R u68 Z1008 68),(R Z7642 u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u56 (R u48 Z2050 48) 56),Z3357,Z6253⟩⟩,⟨⟨⟨(R Z330 u67 67),(R Z6989 u111 111),(R Z330 u67 67),(R Z330 u67 67)⟩,⟨Z1300,(R Z7836 u64 64),Z1300,Z1300⟩,(R u48 Z2458 48),Z3684⟩,⟨⟨(R u68 Z581 68),Z7242,(R u68 Z581 68),(R u68 Z581 68)⟩,Z1569,(R u56 (R u53 Z2754 53) 56),(R (R Z4745 u14 14) u78 78)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z7447,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,Z1924,(R u123 Z3088 123),(R (R Z5236 u32 32) u96 96)⟩,⟨⟨(R u117 Z1064 117),(R Z7677 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R (R u106 (R Z2186 u105 105) 106) u122 122),Z3415,(R Z6557 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z6721,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1088,Z7683,Z1088,Z1088⟩,Z2196,Z3424⟩,⟨⟨(R u4 Z339 4),(R Z7008 u64 64),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1313,(R (R Z7841 u64 64) u111 111),Z1313,Z1313⟩,(R u48 Z2467 48),Z3738⟩,⟨⟨(R u68 Z590 68),Z7251,(R u68 Z590 68),(R u68 Z590 68)⟩,Z1595,(R u53 Z2760 53),(R (R (R (R Z4755 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z7462,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1945,(R u57 (R u53 Z3110 53) 57),(R (R Z5245 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z6838 u64 64),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1122,(R Z7720 u111 111),Z1122,Z1122⟩,(R u106 Z2284 106),Z3495⟩,⟨⟨(R u68 Z377 68),(R Z7081 u64 64),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1394,(R (R Z2608 u113 113) u122 122),Z3794⟩,⟨⟨Z705,Z7295,Z705,Z705⟩,(R (R Z1738 u2 2) u42 42),(R u53 Z2819 53),(R (R Z4841 u14 14) u78 78)⟩,⟨⟨(R Z914 u66 66),Z7516,(R Z914 u66 66),(R Z914 u66 66)⟩,Z1973,(R (R Z3207 u122 122) u125 125),(R (R Z5603 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6905,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1164,(R Z7768 u64 64),Z1164,Z1164⟩,Z2348,Z3579⟩,⟨⟨(R (R (R Z466 u2 2) u14 14) u42 42),(R Z7172 u64 64),(R (R (R Z466 u2 2) u14 14) u42 42),(R (R (R Z466 u2 2) u14 14) u42 42)⟩,Z1473,(R u56 Z2678 56),Z3839⟩,⟨⟨Z721,(R Z7361 u64 64),Z721,Z721⟩,(R (R Z1815 u67 67) u100 100),(R u57 Z2918 57),(R (R Z4908 u32 32) u96 96)⟩,⟨⟨(R u4 Z980 4),Z7600,(R u4 Z980 4),(R u4 Z980 4)⟩,(R Z2024 u111 111),Z3317,Z5660⟩⟩,⟨⟨⟨Z281,(R Z6943 u111 111),Z281,Z281⟩,⟨Z1209,(R (R Z7816 u64 64) u111 111),Z1209,Z1209⟩,(R u48 Z2408 48),Z3641⟩,⟨⟨(R u4 Z554 4),(R Z7199 u111 111),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1535,(R u53 Z2729 53),Z3881⟩,⟨⟨(R Z754 u111 111),Z7429,(R Z754 u111 111),(R Z754 u111 111)⟩,(R u53 Z1885 53),(R u123 (R u121 Z3039 121) 123),(R (R Z5102 u32 32) u96 96)⟩,⟨⟨(R u68 Z1016 68),Z7656,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3376,Z6453⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z6755,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1100,(R Z7687 u64 64),Z1100,Z1100⟩,Z2224,Z3430⟩,⟨⟨(R u4 Z346 4),(R Z7024 u111 111),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z7848 u64 64),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,(R (R u48 Z2478 48) u64 64),Z3758⟩,⟨⟨(R Z620 u14 14),Z7260,(R Z620 u14 14),(R Z620 u14 14)⟩,(R (R Z1604 u91 91) u96 96),(R u117 Z2784 117),(R (R Z4788 u14 14) u78 78)⟩,⟨⟨(R Z885 u2 2),(R Z7476 u111 111),(R Z885 u2 2),(R Z885 u2 2)⟩,Z1957,Z3176,(R (R Z5349 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z6862 u64 64),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1126,(R Z7726 u64 64),Z1126,Z1126⟩,Z2302,Z3505⟩,⟨⟨Z387,Z7126,Z387,Z387⟩,(R (R Z1441 u91 91) u96 96),(R Z2634 u59 59),Z3801⟩,⟨⟨Z709,Z7303,Z709,Z709⟩,Z1765,(R u117 Z2844 117),(R (R Z4848 u14 14) u78 78)⟩,⟨⟨(R Z940 u3 3),(R Z7563 u64 64),(R Z940 u3 3),(R Z940 u3 3)⟩,Z1977,(R (R Z3233 u59 59) u64 64),(R (R Z5620 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z6916 u64 64),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1175,(R Z7793 u64 64),Z1175,Z1175⟩,(R u48 Z2362 48),Z3589⟩,⟨⟨Z493,Z7178,Z493,Z493⟩,(R (R Z1495 u89 89) u125 125),Z2690,Z3860⟩,⟨⟨Z725,(R Z7389 u111 111),Z725,Z725⟩,(R u4 Z1825 4),(R (R u57 Z2929 57) u59 59),(R (R Z4986 u32 32) u96 96)⟩,⟨⟨(R u4 Z987 4),(R Z7626 u64 64),(R u4 Z987 4),(R u4 Z987 4)⟩,(R Z2028 u111 111),Z3331,Z5795⟩⟩,⟨⟨⟨(R Z306 u3 3),(R Z6970 u64 64),(R Z306 u3 3),(R Z306 u3 3)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z7822 u64 64),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,Z2413,Z3647⟩,⟨⟨(R u4 Z561 4),(R Z7224 u111 111),(R u4 Z561 4),(R u4 Z561 4)⟩,(R (R Z1550 u78 78) u96 96),(R u117 Z2740 117),Z3885⟩,⟨⟨Z758,(R Z7433 u64 64),Z758,Z758⟩,(R u117 Z1907 117),(R (R Z3074 u59 59) u64 64),(R (R Z5119 u32 32) u96 96)⟩,⟨⟨(R u53 Z1036 53),Z7661,(R u53 Z1036 53),(R u53 Z1036 53)⟩,(R u57 Z2102 57),Z3384,(R Z6521 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6792 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z7700,Z1108,Z1108⟩,Z2242,Z3469⟩,⟨⟨(R u4 Z353 4),(R Z7036 u64 64),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u27 Z1343 27),(R (R Z7852 u64 64) u111 111),(R u27 Z1343 27),(R u27 Z1343 27)⟩,(R u57 (R u53 Z2525 53) 57),Z3775⟩,⟨⟨Z640,(R Z7280 u111 111),Z640,Z640⟩,(R u65 Z1698 65),(R u117 Z2788 117),(R (R (R (R Z4827 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z895,(R Z7482 u64 64),Z895,Z895⟩,Z1963,(R Z3182 u64 64),(R (R Z5513 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6879,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1132,(R Z7732 u64 64),Z1132,Z1132⟩,Z2319,Z3546⟩,⟨⟨(R u65 Z415 65),(R Z7151 u64 64),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1445 u91 91) u96 96),Z2649,Z3826⟩,⟨⟨Z713,Z7320,Z713,Z713⟩,(R Z1788 u3 3),(R u117 Z2848 117),(R (R Z4874 u14 14) u78 78)⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z7576,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,Z1995,(R (R Z3261 u111 111) u125 125),(R (R Z5627 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z251 u2 2),Z6923,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1179,Z7801,Z1179,Z1179⟩,(R u106 Z2391 106),Z3595⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R Z7185 u111 111),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,(R (R Z1499 u89 89) u125 125),(R (R Z2715 u100 100) u120 120),Z3868⟩,⟨⟨Z736,(R Z7397 u64 64),Z736,Z736⟩,(R u4 Z1833 4),(R u57 Z2951 57),Z5021⟩,⟨⟨(R u68 Z1002 68),Z7637,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u56 Z2033 56),Z3352,Z6129⟩⟩,⟨⟨⟨Z327,Z6980,Z327,Z327⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z7832 u64 64),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z2421,Z3675⟩,⟨⟨(R u68 Z574 68),(R Z7235 u111 111),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u27 Z1565 27),(R u117 Z2751 117),(R (R Z4739 u14 14) u78 78)⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z7441 u111 111),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,(R u117 Z1914 117),(R u123 Z3085 123),(R (R Z5126 u32 32) u96 96)⟩,⟨⟨(R u117 Z1056 117),Z7674,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u106 Z2180 106),Z3390,Z6545⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z6823,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1117,Z7706,Z1117,Z1117⟩,(R u48 Z2261 48),Z3488⟩,⟨⟨(R u68 Z367 68),Z7070,(R u68 Z367 68),(R u68 Z367 68)⟩,(R u27 Z1358 27),Z2582,Z3787⟩,⟨⟨(R Z648 u78 78),(R Z7289 u64 64),(R Z648 u78 78),(R Z648 u78 78)⟩,(R (R Z1734 u2 2) u42 42),(R u56 (R u53 Z2809 53) 56),(R (R (R (R Z4833 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z903,(R Z7486 u111 111),Z903,Z903⟩,Z1969,Z3200,(R (R Z5587 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z6883 u64 64),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1146,(R Z7758 u64 64),Z1146,Z1146⟩,(R (R (R Z2344 u105 105) u111 111) u125 125),Z3564⟩,⟨⟨Z440,Z7161,Z440,Z440⟩,Z1469,Z2668,Z3830⟩,⟨⟨Z717,(R Z7342 u64 64),Z717,Z717⟩,Z1802,(R (R u56 Z2883 56) u64 64),(R (R Z4882 u14 14) u78 78)⟩,⟨⟨Z970,(R Z7587 u64 64),Z970,Z970⟩,Z2010,(R (R Z3313 u96 96) u112 112),(R (R Z5644 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z6934,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨(R u56 Z1186 56),Z7806,(R u56 Z1186 56),(R u56 Z1186 56)⟩,(R u48 Z2404 48),Z3632⟩,⟨⟨(R (R Z545 u67 67) u91 91),Z7192,(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,Z1509,(R u53 Z2721 53),Z3876⟩,⟨⟨Z743,Z7421,Z743,Z743⟩,(R u4 Z1838 4),(R u123 (R u121 Z3027 121) 123),Z5042⟩,⟨⟨(R u68 Z1010 68),Z7646,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2060,Z3359,Z6309⟩⟩,⟨⟨⟨(R Z332 u67 67),(R Z6991 u64 64),(R Z332 u67 67),(R Z332 u67 67)⟩,⟨Z1302,(R Z7837 u111 111),Z1302,Z1302⟩,(R u48 Z2459 48),Z3719⟩,⟨⟨(R u68 Z583 68),Z7244,(R u68 Z583 68),(R u68 Z583 68)⟩,(R u27 Z1571 27),(R u56 (R u53 Z2755 53) 56),(R (R Z4746 u14 14) u78 78)⟩,⟨⟨(R u1 Z814 1),(R Z7450 u111 111),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1935,Z3095,(R (R Z5238 u32 32) u96 96)⟩,⟨⟨(R u117 Z1067 117),Z7678,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R (R u106 (R Z2187 u105 105) 106) u122 122),Z3417,Z6561⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6725,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1090,(R Z7684 u64 64),Z1090,Z1090⟩,Z2207,Z3425⟩,⟨⟨(R u4 Z340 4),(R Z7015 u64 64),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1326,(R Z7842 u64 64),Z1326,Z1326⟩,(R u48 Z2469 48),Z3739⟩,⟨⟨(R u68 Z592 68),(R Z7254 u111 111),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1599,(R u53 Z2761 53),(R (R Z4765 u14 14) u78 78)⟩,⟨⟨Z864,(R Z7467 u64 64),Z864,Z864⟩,Z1947,(R u57 (R u53 Z3116 53) 57),(R (R Z5246 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z6842,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1123,Z7721,Z1123,Z1123⟩,(R (R Z2293 u100 100) u112 112),Z3496⟩,⟨⟨(R u68 Z378 68),Z7089,(R u68 Z378 68),(R u68 Z378 68)⟩,(R u27 Z1398 27),(R (R Z2611 u113 113) u122 122),Z3795⟩,⟨⟨Z706,Z7296,Z706,Z706⟩,(R u106 Z1743 106),(R u53 Z2820 53),(R (R Z4843 u14 14) u78 78)⟩,⟨⟨(R Z915 u66 66),(R Z7530 u64 64),(R Z915 u66 66),(R Z915 u66 66)⟩,Z1974,(R (R Z3209 u122 122) u125 125),(R (R Z5606 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6906,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1165,(R Z7786 u64 64),Z1165,Z1165⟩,(R u48 Z2350 48),Z3583⟩,⟨⟨(R u106 Z476 106),Z7173,(R u106 Z476 106),(R u106 Z476 106)⟩,Z1476,(R u56 Z2679 56),Z3854⟩,⟨⟨Z722,(R Z7367 u111 111),Z722,Z722⟩,(R (R Z1816 u67 67) u100 100),(R u57 Z2926 57),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R u4 Z982 4),(R Z7617 u64 64),(R u4 Z982 4),(R u4 Z982 4)⟩,(R Z2025 u111 111),Z3319,Z5717⟩⟩,⟨⟨⟨(R Z302 u3 3),Z6944,(R Z302 u3 3),(R Z302 u3 3)⟩,⟨Z1211,(R Z7817 u64 64),Z1211,Z1211⟩,(R u48 Z2409 48),Z3642⟩,⟨⟨(R u4 Z555 4),Z7200,(R u4 Z555 4),(R u4 Z555 4)⟩,Z1544,(R u53 Z2735 53),Z3882⟩,⟨⟨(R Z755 u111 111),Z7430,(R Z755 u111 111),(R Z755 u111 111)⟩,(R u117 Z1900 117),Z3052,(R (R Z5115 u32 32) u96 96)⟩,⟨⟨Z1023,(R Z7657 u111 111),Z1023,Z1023⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3378,(R Z6489 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6781,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1104,Z7695,Z1104,Z1104⟩,(R u123 Z2225 123),Z3441⟩,⟨⟨(R u4 Z347 4),(R Z7026 u64 64),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z7849 u111 111),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,(R u57 (R u53 Z2512 53) 57),Z3759⟩,⟨⟨(R Z621 u14 14),(R Z7262 u111 111),(R Z621 u14 14),(R Z621 u14 14)⟩,(R u1 Z1663 1),(R u117 Z2785 117),(R (R (R (R Z4813 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R Z887 u2 2),Z7477,(R Z887 u2 2),(R Z887 u2 2)⟩,Z1959,(R Z3179 u64 64),Z5352⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z6868 u64 64),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1127,(R Z7729 u64 64),Z1127,Z1127⟩,Z2304,Z3506⟩,⟨⟨(R u1 Z389 1),(R Z7127 u64 64),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1442 u91 91) u96 96),(R Z2635 u59 59),Z3803⟩,⟨⟨Z710,(R Z7304 u111 111),Z710,Z710⟩,Z1770,(R u117 Z2845 117),(R (R Z4851 u14 14) u78 78)⟩,⟨⟨Z944,(R (R Z7565 u64 64) u111 111),Z944,Z944⟩,Z1982,(R (R Z3234 u59 59) u64 64),(R (R Z5622 u32 32) u96 96)⟩⟩,⟨⟨⟨Z228,Z6917,Z228,Z228⟩,⟨Z1176,(R Z7794 u111 111),Z1176,Z1176⟩,(R u106 Z2379 106),Z3591⟩,⟨⟨(R u27 Z512 27),Z7179,(R u27 Z512 27),(R u27 Z512 27)⟩,(R (R Z1496 u89 89) u125 125),Z2694,Z3861⟩,⟨⟨Z732,(R Z7392 u111 111),Z732,Z732⟩,(R u4 Z1827 4),(R u57 Z2947 57),(R (R Z4988 u32 32) u96 96)⟩,⟨⟨(R u4 Z989 4),(R Z7629 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z2029 u111 111),Z3337,Z5854⟩⟩,⟨⟨⟨Z316,Z6972,Z316,Z316⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z7827 u111 111),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,Z2415,Z3649⟩,⟨⟨(R u4 Z563 4),(R Z7226 u64 64),(R u4 Z563 4),(R u4 Z563 4)⟩,(R (R Z1552 u78 78) u96 96),(R u117 Z2741 117),Z3886⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z7435,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,(R u117 Z1909 117),(R (R Z3075 u59 59) u64 64),(R (R Z5122 u32 32) u96 96)⟩,⟨⟨(R u53 Z1038 53),(R Z7666 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u106 Z2173 106),Z3385,Z6533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6805 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1110,Z7701,Z1110,Z1110⟩,(R u48 Z2248 48),Z3470⟩,⟨⟨(R u68 Z361 68),Z7038,(R u68 Z361 68),(R u68 Z361 68)⟩,(R u27 Z1346 27),Z2560,Z3776⟩,⟨⟨Z641,(R Z7282 u64 64),Z641,Z641⟩,(R (R Z1706 u105 105) u113 113),(R u117 Z2789 117),(R (R (R (R Z4829 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z897,(R Z7483 u111 111),Z897,Z897⟩,Z1965,Z3183,(R (R Z5516 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z6880 u64 64),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1134,(R Z7740 u64 64),Z1134,Z1134⟩,Z2321,Z3547⟩,⟨⟨(R u65 Z418 65),Z7152,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1446 u96 96),(R Z2662 u113 113),Z3827⟩,⟨⟨Z714,Z7323,Z714,Z714⟩,(R Z1789 u3 3),(R u56 Z2878 56),(R (R Z4875 u14 14) u78 78)⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R Z7577 u64 64),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,Z1998,Z3291,(R (R Z5630 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),(R Z6929 u111 111),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1180,(R Z7802 u64 64),Z1180,Z1180⟩,(R (R Z2398 u78 78) u112 112),Z3596⟩,⟨⟨(R Z541 u67 67),(R Z7187 u64 64),(R Z541 u67 67),(R Z541 u67 67)⟩,Z1500,(R Z2716 u100 100),Z3873⟩,⟨⟨Z737,Z7405,Z737,Z737⟩,(R u4 Z1834 4),(R u57 Z2953 57),Z5028⟩,⟨⟨(R u68 Z1004 68),(R Z7640 u111 111),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u56 (R u48 Z2038 48) 56),Z3353,Z6185⟩⟩,⟨⟨⟨(R Z328 u67 67),(R Z6981 u64 64),(R Z328 u67 67),(R Z328 u67 67)⟩,⟨Z1288,(R Z7834 u111 111),Z1288,Z1288⟩,(R u48 Z2455 48),Z3680⟩,⟨⟨(R u68 Z577 68),(R Z7237 u64 64),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u27 Z1566 27),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4740 u14 14) u78 78)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z7442,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,(R u117 Z1917 117),(R u123 Z3086 123),(R (R Z5222 u32 32) u96 96)⟩,⟨⟨(R u117 Z1058 117),(R Z7675 u111 111),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R u106 (R Z2183 u105 105) 106) u122 122),Z3412,Z6549⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R Z6828 u64 64),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1118,(R Z7715 u111 111),Z1118,Z1118⟩,(R u106 Z2271 106),Z3489⟩,⟨⟨(R u68 Z371 68),Z7071,(R u68 Z371 68),(R u68 Z371 68)⟩,(R (R u27 Z1363 27) u59 59),Z2585,Z3789⟩,⟨⟨(R Z649 u78 78),(R Z7290 u111 111),(R Z649 u78 78),(R Z649 u78 78)⟩,(R Z1735 u2 2),(R u56 (R u53 Z2810 53) 56),(R (R (R (R Z4835 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z908,(R (R Z7487 u64 64) u111 111),Z908,Z908⟩,Z1970,Z3204,(R (R Z5589 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z6900 u64 64),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1158,(R Z7762 u64 64),Z1158,Z1158⟩,(R (R Z2345 u111 111) u125 125),Z3566⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R Z7162 u64 64),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,Z1470,(R u56 Z2671 56),Z3831⟩,⟨⟨Z718,(R Z7350 u111 111),Z718,Z718⟩,Z1808,(R (R u56 Z2884 56) u64 64),(R (R Z4892 u14 14) u78 78)⟩,⟨⟨(R u4 Z973 4),Z7595,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2013,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z5645 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z277 u66 66),Z6935,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R u56 Z1189 56),(R Z7807 u64 64),(R u56 Z1189 56),(R u56 Z1189 56)⟩,(R u48 Z2405 48),Z3633⟩,⟨⟨Z546,Z7193,Z546,Z546⟩,Z1518,(R u53 Z2724 53),Z3877⟩,⟨⟨Z745,(R Z7422 u64 64),Z745,Z745⟩,Z1871,(R u123 (R u121 Z3028 121) 123),Z5044⟩,⟨⟨(R u68 Z1012 68),(R Z7651 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3372,Z6361⟩⟩,⟨⟨⟨(R Z333 u67 67),Z6995,(R Z333 u67 67),(R Z333 u67 67)⟩,⟨Z1305,Z7838,Z1305,Z1305⟩,(R u48 Z2461 48),Z3733⟩,⟨⟨(R u68 Z586 68),(R Z7245 u111 111),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u27 Z1572 27),(R u56 (R u53 Z2756 53) 56),(R (R Z4748 u14 14) u78 78)⟩,⟨⟨(R u65 Z840 65),(R Z7452 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1937,Z3097,(R (R Z5239 u32 32) u96 96)⟩,⟨⟨Z1076,(R Z7679 u111 111),Z1076,Z1076⟩,(R (R u106 Z2188 106) u122 122),Z3418,(R Z6565 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19098 ok19098)
