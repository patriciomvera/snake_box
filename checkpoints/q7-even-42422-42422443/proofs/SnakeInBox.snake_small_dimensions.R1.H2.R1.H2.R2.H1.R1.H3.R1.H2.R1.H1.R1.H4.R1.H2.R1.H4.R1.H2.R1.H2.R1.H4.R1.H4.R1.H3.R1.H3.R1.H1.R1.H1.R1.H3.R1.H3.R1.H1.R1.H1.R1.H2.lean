import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s16163 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 7516618798) (lf 155659) (lf 155659)) (node (lf 3691421747) (lf 8322285658) (lf 3691421747) (lf 3691421747)) (node (lf 909355) (lf 17181573200) (lf 909355) (lf 909355)) (lf 8925921332)) (node (node (lf 774698310208405636) (lf 126452159529006) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638576148527) (lf 96766553096206) (lf 34638576148527) (lf 34638576148527)) (lf 1040507) (lf 3490037788)) (node (node (lf 50029725442067) (lf 113258019799094) (lf 50029725442067) (lf 50029725442067)) (node (lf 8707800064226900869260) (lf 103364428267546) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3350935) (lf 6443188252)) (node (node (lf 126455045701766) (lf 1144016568390221882) (lf 126455045701766) (lf 126455045701766)) (node (lf 12765696389844703002698) (lf 7674728331454972461094) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3408255) (lf 927828390294700062))) (node (node (node (lf 1597603) (lf 102260219002926) (lf 1597603) (lf 1597603)) (node (lf 3825655849) (lf 139646433460320) (lf 3825655849) (lf 3825655849)) (lf 8389501029) (lf 8926396470)) (node (node (lf 3288473615) (lf 102262098051124) (lf 3288473615) (lf 3288473615)) (node (lf 175926021685304) (lf 846764700808478740) (lf 175926021685304) (lf 175926021685304)) (lf 141304358756543) (lf 6442876956)) (node (node (lf 52228882915343) (lf 6711672886) (lf 52228882915343) (lf 52228882915343)) (node (lf 131405532684431) (lf 936845490254381104) (lf 131405532684431) (lf 131405532684431)) (lf 3359067) (lf 139646433460252)) (node (node (lf 3154485291) (lf 112158508351564) (lf 3154485291) (lf 3154485291)) (node (lf 52232909938767) (lf 8191210149419573297200) (lf 52232909938767) (lf 52232909938767)) (lf 126452897726492) (lf 1144001175227334686))) (node (node (node (lf 1630343) (lf 1144026463994478638) (lf 1630343) (lf 1630343)) (node (lf 1548349) (lf 6493947545257412608012) (lf 1548349) (lf 1548349)) (lf 7449731119) (lf 9060483156)) (node (node (lf 10403094675) (lf 117655261069364) (lf 10403094675) (lf 10403094675)) (node (lf 127007486189767) (lf 8191291198819703324692) (lf 127007486189767) (lf 127007486189767)) (lf 3211535) (lf 8321941532)) (node (node (lf 105014032031887) (lf 8486421110491804434490) (lf 105014032031887) (lf 105014032031887)) (node (lf 114912791199944) (lf 12751994942) (lf 114912791199944) (lf 114912791199944)) (lf 3506533) (lf 86867861422110)) (node (node (lf 97318390243469) (lf 113258019946574) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332690018385) (lf 103366441533496) (lf 53332690018385) (lf 53332690018385)) (lf 86870478979102) (lf 94564040212524))) (node (node (node (lf 7379454317793767374980) (lf 117656066375726) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 68723570745373) (lf 81373390077966) (lf 68723570745373) (lf 68723570745373)) (lf 8523800679) (lf 8926494832)) (node (node (lf 963857191877664902) (lf 102260621656118) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 14564335817) (lf 103364159832086) (lf 14564335817) (lf 14564335817)) (lf 3359023) (lf 112156629106716)) (node (node (lf 11208532131) (lf 102261024571450) (lf 11208532131) (lf 11208532131)) (node (lf 52232641372183) (lf 7674638258362913259556) (lf 52232641372183) (lf 52232641372183)) (lf 3391859) (lf 86867861487646)) (node (node (lf 34637770743823) (lf 126452159529044) (lf 34637770743823) (lf 34637770743823)) (node (lf 130857454854342) (lf 1153040264614051902) (lf 130857454854342) (lf 130857454854342)) (lf 94566926385196) (lf 963864884297777196)))) (node (node (node (node (lf 1138821) (lf 112155286749230) (lf 1138821) (lf 1138821)) (node (lf 31339638464533) (lf 126452159529050) (lf 31339638464533) (lf 31339638464533)) (node (lf 109412288176133264657432618) (lf 17181687902) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 8926265396)) (node (node (lf 81604190059559036492267526) (lf 112155286749236) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34638307647519) (lf 8191201123528620867598) (lf 34638307647519) (lf 34638307647519)) (lf 1711436586065690684) (lf 6040174620)) (node (node (lf 102265185853586) (lf 8322187318) (lf 102265185853586) (lf 102265185853586)) (node (lf 1695823) (lf 122056126218266) (lf 1695823) (lf 1695823)) (lf 3522881) (lf 139646433181724)) (node (node (lf 3825541157) (lf 927853680941187148) (lf 3825541157) (lf 3825541157)) (node (lf 104576584825607806998102042) (lf 1153040263003439142) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3539327) (lf 86867861733406))) (node (node (node (lf 303109) (lf 1035930175722176558) (lf 303109) (lf 303109)) (node (lf 94905178124558541550665770) (lf 1144040757645934694) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8389500973) (lf 102263507877946)) (node (node (lf 10805715087) (lf 963882476215304244) (lf 10805715087) (lf 10805715087)) (node (lf 13356277955) (lf 7674638249566820237332) (lf 13356277955) (lf 13356277955)) (lf 1153061708313116862) (lf 8321925148)) (node (node (lf 88521357615255) (lf 7517012022) (lf 88521357615255) (lf 88521357615255)) (node (lf 8781650092566125297806) (lf 140749300826160) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3490139) (lf 7600833264370896437278)) (node (node (lf 3154468875) (lf 113256140800078) (lf 3154468875) (lf 3154468875)) (node (lf 69825364451359) (lf 1153029268558086192) (lf 69825364451359) (lf 69825364451359)) (lf 86870344450078) (lf 927836086473179180))) (node (node (node (lf 1384583) (lf 113256140750894) (lf 1384583) (lf 1384583)) (node (lf 8389107771) (lf 6936768482219049484300) (lf 8389107771) (lf 8389107771)) (lf 62129722695761) (lf 9060614234)) (node (node (lf 10000416900) (lf 7516930100) (lf 10000416900) (lf 10000416900)) (node (lf 8486430125394151096454) (lf 1153006177068728342) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3211543) (lf 102260219002908)) (node (node (lf 7010483411371519295630) (lf 927843784262795322) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 114912656949392) (lf 140750777221190) (lf 114912656949392) (lf 114912656949392)) (lf 3457383) (lf 837756396002246686)) (node (node (lf 130304007577741) (lf 1144027563506401358) (lf 130304007577741) (lf 130304007577741)) (node (lf 193520556769360) (lf 7674728341350577111096) (lf 193520556769360) (lf 193520556769360)) (lf 1035914784774340638) (lf 927836086473244716))) (node (node (node (lf 1812062219) (lf 126450683035694) (lf 1812062219) (lf 1812062219)) (node (lf 1548460) (lf 84671925010446) (lf 1548460) (lf 1548460)) (lf 7986798647) (lf 139646903238780)) (node (node (lf 5972893719) (lf 102262098051126) (lf 5972893719) (lf 5972893719)) (node (lf 6107537483) (lf 17181098006) (lf 6107537483) (lf 6107537483)) (lf 3424565) (lf 113257214492700)) (node (node (lf 55528894341157) (lf 1144016568389943354) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311441649815) (lf 7674728330355460833316) (lf 119311441649815) (lf 119311441649815)) (lf 3449251) (lf 86869740535838)) (node (node (lf 91277957943850287122169870) (lf 1035945568885227606) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62129454243941) (lf 7674737355146901635140) (lf 62129454243941) (lf 62129454243941)) (lf 102263507337262) (lf 94564711661612)))) (node (node (node (node (lf 1138823) (lf 6040240174) (lf 1138823) (lf 1138823)) (node (lf 34638441930791) (lf 7517012064) (lf 34638441930791) (lf 34638441930791)) (lf 1958091) (lf 8926494772)) (node (node (lf 113810124972175) (lf 6442893364) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819316894) (lf 7674728318260832927758) (lf 12819316894) (lf 12819316894)) (lf 2089087) (lf 139646432821276)) (node (node (lf 33537051025429) (lf 117655261069366) (lf 33537051025429) (lf 33537051025429)) (node (lf 52232104501263) (lf 11007164452) (lf 52232104501263) (lf 52232104501263)) (lf 3490125) (lf 8322285596)) (node (node (lf 12416524455) (lf 963882476886474828) (lf 12416524455) (lf 12416524455)) (node (lf 69825498701915) (lf 7010609521500759752752) (lf 69825498701915) (lf 69825498701915)) (lf 9060122652) (lf 963857189998084126))) (node (node (node (lf 1613957) (lf 927853678659469358) (lf 1613957) (lf 1613957)) (node (lf 94905178124557991190806554) (lf 936838889090973732) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8523751535) (lf 112159112429644)) (node (node (lf 11879456909) (lf 112158508154932) (lf 11879456909) (lf 11879456909)) (node (lf 918844288368394372) (lf 101165002326036) (lf 918844288368394372) (lf 918844288368394372)) (lf 3416479) (lf 113254932594716)) (node (node (lf 105014166282391) (lf 1144040757645852726) (lf 105014166282391) (lf 105014166282391)) (node (lf 53331750412365) (lf 999900283084193848) (lf 53331750412365) (lf 53331750412365)) (lf 3408225) (lf 8486276979910565527582)) (node (node (lf 12550758563) (lf 963883577471844430) (lf 12550758563) (lf 12550758563)) (node (lf 140202699579599) (lf 114361021104176) (lf 140202699579599) (lf 140202699579599)) (lf 86865042718725) (lf 94564442816556))) (node (node (node (lf 1384581) (lf 6711574574) (lf 1384581) (lf 1384581)) (node (lf 4094074925) (lf 7010609501709550452748) (lf 4094074925) (lf 4094074925)) (lf 13577312605488510795824) (lf 8926396512)) (node (node (lf 84023517438318590189256710) (lf 8322285620) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5973352521) (lf 10738647062) (lf 5973352521) (lf 5973352521)) (lf 3522847) (lf 102261292744732)) (node (node (lf 8191210140627843072142) (lf 1035930175722389562) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 48933972254741) (lf 140751985180760) (lf 48933972254741) (lf 48933972254741)) (lf 3285391) (lf 86868935213086)) (node (node (lf 8707709974640019669132) (lf 7516930132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13134568226422340206660) (lf 17181376568) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 86870479306782) (lf 94565516623916))) (node (node (node (lf 11476770955) (lf 126450683084846) (lf 11476770955) (lf 11476770955)) (node (lf 4228341791) (lf 10738581518) (lf 4228341791) (lf 4228341791)) (lf 2105529) (lf 86868935032860)) (node (node (lf 12416393367) (lf 112156897542198) (lf 12416393367) (lf 12416393367)) (node (lf 13758980291) (lf 999887088542007322) (lf 13758980291) (lf 13758980291)) (lf 3473719) (lf 6040485916)) (node (node (lf 1368103) (lf 1144016568389992506) (lf 1368103) (lf 1368103)) (node (lf 122060220711062) (lf 96768163708966) (lf 122060220711062) (lf 122060220711062)) (lf 3391869) (lf 7896044219945569435678)) (node (node (lf 3288719405) (lf 117655261151318) (lf 3288719405) (lf 3288719405)) (node (lf 15638257833) (lf 8560226106682844512324) (lf 15638257833) (lf 15638257833)) (lf 9060483118) (lf 1144008871808630828)))) (node (node (node (node (lf 1335435) (lf 7516635182) (lf 1335435) (lf 1335435)) (node (lf 93696104730989123407855654) (lf 126452159529056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7584194661) (lf 112159112134710)) (node (node (lf 927828394321764486) (lf 927843783054671924) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4228358193) (lf 17181032462) (lf 4228358193) (lf 4228358193)) (lf 14093884496544365527102) (lf 113254932578332)) (node (node (lf 17044242358287) (lf 6711623734) (lf 17044242358287) (lf 17044242358287)) (node (lf 114912858300615) (lf 140748629737510) (lf 114912858300615) (lf 114912858300615)) (lf 3424597) (lf 126451354222620)) (node (node (lf 12416589993) (lf 112157702963276) (lf 12416589993) (lf 12416589993)) (node (lf 53332690001951) (lf 1153024870511509552) (lf 53332690001951) (lf 53332690001951)) (lf 113258757996572) (lf 86869740879902))) (node (node (node (lf 581639) (lf 112156629106734) (lf 581639) (lf 581639)) (node (lf 104466222637210) (lf 2097251) (lf 104466222637210) (lf 104466222637210)) (lf 7449927759) (lf 113258623959118)) (node (node (lf 14027202705) (lf 6040485940) (lf 14027202705) (lf 14027202705)) (node (lf 1630279) (lf 104463537258516) (lf 1630279) (lf 1630279)) (lf 3178761) (lf 6442893340)) (node (node (lf 122608365609119) (lf 7600977394952135344186) (lf 122608365609119) (lf 122608365609119)) (node (lf 62128917192781) (lf 999902482107449404) (lf 62128917192781) (lf 62128917192781)) (lf 3514795) (lf 86864908632094)) (node (node (lf 97318390292645) (lf 113257214591054) (lf 97318390292645) (lf 97318390292645)) (node (lf 139652943757518) (lf 1153040263674527792) (lf 139652943757518) (lf 139652943757518)) (lf 837756396002066439) (lf 94566321864748))) (node (node (node (lf 1646737) (lf 117654187327534) (lf 1646737) (lf 1646737)) (node (lf 8389107757) (lf 122055186694156) (lf 8389107757) (lf 8389107757)) (lf 974899) (lf 8926396516)) (node (node (lf 118208171532435) (lf 8322416692) (lf 118208171532435) (lf 118208171532435)) (node (lf 14027399367) (lf 1153012774138593302) (lf 14027399367) (lf 14027399367)) (lf 3375405) (lf 1144016568389681180)) (node (node (lf 10805821584) (lf 963872581281824826) (lf 10805821584) (lf 10805821584)) (node (lf 1761367) (lf 140752387833950) (lf 1761367) (lf 1761367)) (lf 3457393) (lf 918821190502891550)) (node (node (lf 34637904994343) (lf 8322285652) (lf 34637904994343) (lf 34637904994343)) (node (lf 57731273252903) (lf 118759872987196) (lf 57731273252903) (lf 57731273252903)) (lf 94566925910060) (lf 837764097012875308))) (node (node (node (lf 13624369291) (lf 126450683117614) (lf 13624369291) (lf 13624369291)) (node (lf 8523341879) (lf 7674593210272011567118) (lf 8523341879) (lf 8523341879)) (lf 17248755897) (lf 837764092583575580)) (node (node (lf 12416458905) (lf 113255738097718) (lf 12416458905) (lf 12416458905)) (node (lf 114912724082829) (lf 96767358402586) (lf 114912724082829) (lf 114912724082829)) (lf 3440955) (lf 139646433132572)) (node (node (lf 127004935774371) (lf 1035930177198932026) (lf 127004935774371) (lf 127004935774371)) (node (lf 53332287348761) (lf 8191201136722760400934) (lf 53332287348761) (lf 53332287348761)) (lf 3506557) (lf 837756400431480862)) (node (node (lf 11879678120) (lf 117656066588758) (lf 11879678120) (lf 11879678120)) (node (lf 893003) (lf 1153040265150922822) (lf 893003) (lf 893003)) (lf 8926396462) (lf 3624304686))))) (node (node (node (node (node (lf 286731) (lf 8321925166) (lf 286731) (lf 286731)) (node (lf 3959857203) (lf 139646433230938) (lf 3959857203) (lf 3959857203)) (node (lf 811083) (lf 1153043564356943952) (lf 811083) (lf 811083)) (lf 102263507337268)) (node (node (lf 918828891648401540) (lf 8322416686) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 69823216705591) (lf 1153018271159943182) (lf 69823216705591) (lf 69823216705591)) (lf 1007707) (lf 3624255516)) (node (node (lf 50031738724379) (lf 117653516222518) (lf 50031738724379) (lf 50031738724379)) (node (lf 1062963875027697804) (lf 1153024869035114522) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3375425) (lf 6711623708)) (node (node (lf 1384489) (lf 7896134317226884448332) (lf 1384489) (lf 1384489)) (node (lf 12765696389844703002650) (lf 1153030367398641702) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3441023) (lf 927828392173748254))) (node (node (node (lf 7158066364012550996100) (lf 963872580610506798) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825639449) (lf 126452159529060) (lf 3825639449) (lf 3825639449)) (lf 7315693645) (lf 8926494774)) (node (node (lf 5435957263) (lf 102262903357492) (lf 5435957263) (lf 5435957263)) (node (lf 175926021685296) (lf 855771900063236116) (lf 175926021685296) (lf 175926021685296)) (lf 140754603065566) (lf 6711312412)) (node (node (lf 34636696838159) (lf 7516979254) (lf 34636696838159) (lf 34636696838159)) (node (lf 8781650092566125297862) (lf 972874287273410608) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3391835) (lf 774706000413687838)) (node (node (lf 3959791659) (lf 1035940072803582028) (lf 3959791659) (lf 3959791659)) (node (lf 69825364451415) (lf 1153025970023153712) (lf 69825364451415) (lf 69825364451415)) (lf 9060614172) (lf 1144001175227432990))) (node (node (node (lf 79791760605869320014184452) (lf 113255335444526) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 4094124085) (lf 846764700271607820) (lf 4094124085) (lf 4094124085)) (lf 17114718439) (lf 8926396500)) (node (node (lf 10403111059) (lf 117656066375732) (lf 10403111059) (lf 10403111059)) (node (lf 118211393151171) (lf 122055723565076) (lf 118211393151171) (lf 118211393151171)) (lf 3244303) (lf 139646432886812)) (node (node (lf 122606218076303) (lf 918836586081779770) (lf 122606218076303) (lf 122606218076303)) (node (lf 941365585509941392) (lf 999903581619077182) (lf 941365585509941392) (lf 941365585509941392)) (lf 3359079) (lf 86868935163934)) (node (node (lf 130304007577765) (lf 1144027563506270286) (lf 130304007577765) (lf 130304007577765)) (node (lf 1585320401457315920) (lf 8191201146618365050936) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 963857190736281630) (lf 94565516607532))) (node (node (node (lf 1138699) (lf 1144031961552699438) (lf 1138699) (lf 1138699)) (node (lf 12685099180) (lf 720658413281001486) (lf 12685099180) (lf 12685099180)) (lf 8523800663) (lf 9060712560)) (node (node (lf 963857191810515078) (lf 102261024309302) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15638077641) (lf 8191201127926667378710) (lf 15638077641) (lf 15638077641)) (lf 3408175) (lf 112158508154908)) (node (node (lf 11476967587) (lf 1035930175722438714) (lf 11476967587) (lf 11476967587)) (node (lf 103367511432038939215151174) (lf 1153018272636338212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3424627) (lf 86868129923102)) (node (node (lf 34637770711055) (lf 8322416724) (lf 34637770711055) (lf 34637770711055)) (node (lf 130857454854310) (lf 122058542137406) (lf 130857454854310) (lf 130857454854310)) (lf 94566926483500) (lf 963864884968865836)))) (node (node (node (node (lf 1204357) (lf 113254932594734) (lf 1204357) (lf 1204357)) (node (lf 33538661720085) (lf 8322416730) (lf 33538661720085) (lf 33538661720085)) (node (lf 1958125) (lf 17181769832) (lf 1958125) (lf 1958125)) (lf 8926298164)) (node (node (lf 81605370651179753903570950) (lf 5637586996) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 69823216672815) (lf 104463134605326) (lf 69823216672815) (lf 69823216672815)) (lf 208915598884924) (lf 6442827804)) (node (node (lf 102265185853578) (lf 117653784674358) (lf 102265185853578) (lf 102265185853578)) (node (lf 52232238784583) (lf 17181130778) (lf 52232238784583) (lf 52232238784583)) (lf 3547567) (lf 6711672860)) (node (node (lf 7046897705) (lf 927853681746493516) (lf 7046897705) (lf 7046897705)) (node (lf 1826911) (lf 6936804530807277813808) (lf 1826911) (lf 1826911)) (lf 86870478536732) (lf 86868935475230))) (node (node (node (lf 1155205) (lf 102262098051118) (lf 1155205) (lf 1155205)) (node (lf 94905178124558541550665754) (lf 1144040757646032998) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15906480301) (lf 927853682350473292)) (node (node (lf 11879456911) (lf 112156226453556) (lf 11879456911) (lf 11879456911)) (node (lf 13624713411) (lf 96766955749396) (lf 13624713411) (lf 13624713411)) (lf 140203706269886) (lf 139646432870428)) (node (node (lf 88521357615247) (lf 8322318390) (lf 88521357615247) (lf 88521357615247)) (node (lf 8781650092566125265038) (lf 936849888300892216) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3539291) (lf 774706002963824670)) (node (node (lf 11611234467) (lf 113257214541902) (lf 11611234467) (lf 11611234467)) (node (lf 69825364418639) (lf 7674737344151785357360) (lf 69825364418639) (lf 69825364418639)) (lf 86870478667806) (lf 94563637510188))) (node (node (node (lf 1646727) (lf 113258019799086) (lf 1646727) (lf 1646727)) (node (lf 33539064504349) (lf 96766418878476) (lf 33539064504349) (lf 33539064504349)) (lf 62129454063665) (lf 139647037456474)) (node (node (lf 10201768068) (lf 8322236468) (lf 10201768068) (lf 10201768068)) (node (lf 8486466157489772093574) (lf 792721505414152214) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 3227927) (lf 963872580610506780)) (node (node (lf 8191075032088930599054) (lf 8486430117691059191866) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5839167571) (lf 13959954512) (lf 5839167571) (lf 5839167571)) (lf 3359083) (lf 918821190502875166)) (node (node (lf 6936768500368374268044) (lf 1144027563506499662) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 827491) (lf 114361557975096) (lf 827491) (lf 827491)) (lf 86870344990750) (lf 94564040228908))) (node (node (node (lf 2885804043) (lf 7516930094) (lf 2885804043) (lf 2885804043)) (node (lf 1564735) (lf 792721504877281294) (lf 1564735) (lf 1564735)) (lf 7986667575) (lf 86864908501020)) (node (node (lf 5973155865) (lf 102262903357494) (lf 5973155865) (lf 5973155865)) (node (lf 6107553867) (lf 846764701211131930) (lf 6107553867) (lf 6107553867)) (lf 3522869) (lf 113258019799068)) (node (node (lf 88253503491431971867082756) (lf 1035930175722487866) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 122060287959238) (lf 7674737337554715590692) (lf 122060287959238) (lf 122060287959238)) (lf 3187075) (lf 1144001175226859550)) (node (node (lf 91277957943850287122137102) (lf 117655261102166) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62129454243881) (lf 8191246189211708604484) (lf 62129454243881) (lf 62129454243881)) (lf 112159112134702) (lf 1144008871808598060)))) (node (node (node (node (lf 1204359) (lf 6442893358) (lf 1204359) (lf 1204359)) (node (lf 34638441930775) (lf 8322318432) (lf 34638441930775) (lf 34638441930775)) (lf 1958059) (lf 8321925127)) (node (node (lf 711647915559436422) (lf 7516635188) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 17047216314) (lf 8191237152325639897102) (lf 17047216314) (lf 17047216314)) (lf 14093884496544902529118) (lf 3624304668)) (node (node (lf 33537051025421) (lf 117656066375734) (lf 33537051025421) (lf 33537051025421)) (node (lf 100949364644900102929465414) (lf 1044925284241702948) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3440975) (lf 139646433230876)) (node (node (lf 15637749927) (lf 963882477960216652) (lf 15637749927) (lf 15637749927)) (node (lf 53332690034719) (lf 7969840213335401267248) (lf 53332690034719) (lf 53332690034719)) (lf 8925921308) (lf 86868935524382))) (node (node (node (lf 122887) (lf 112155823800366) (lf 122887) (lf 122887)) (node (lf 105016045559963) (lf 936839988602601510) (lf 105016045559963) (lf 105016045559963)) (lf 7584211023) (lf 112159112527948)) (node (node (lf 14026940557) (lf 113256140750900) (lf 14026940557) (lf 14026940557)) (node (lf 109964384813188) (lf 7010609506107596963860) (lf 109964384813188) (lf 109964384813188)) (lf 3514795) (lf 5637586972)) (node (node (lf 122606352326807) (lf 8322416694) (lf 122606352326807) (lf 122606352326807)) (node (lf 62127843434573) (lf 140749837697080) (lf 62127843434573) (lf 62127843434573)) (lf 3440993) (lf 774706004842872862)) (node (node (lf 1417261) (lf 963883578277150798) (lf 1417261) (lf 1417261)) (node (lf 122609976598687) (lf 8560226095687728234544) (lf 122609976598687) (lf 122609976598687)) (lf 86865042718727) (lf 94564711252012))) (node (node (node (lf 1646725) (lf 7516880942) (lf 1646725) (lf 1646725)) (node (lf 4094074909) (lf 103363488743436) (lf 4094074909) (lf 4094074909)) (lf 13577312605488242360368) (lf 9060614240)) (node (node (lf 84023517546408279781031942) (lf 139646433230900) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7047094345) (lf 999887088273571862) (lf 7047094345) (lf 7047094345)) (lf 3227941) (lf 1035930175722176540)) (node (node (lf 8191210140077751713934) (lf 102262098264122) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1531272257522516036) (lf 14899478622) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3375473) (lf 86869740519454)) (node (node (lf 8707709976289488437388) (lf 8322236500) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13134568226422340206628) (lf 104466221613116) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 1144001175697211422) (lf 94566321930284))) (node (node (node (lf 10403045515) (lf 7516979246) (lf 10403045515) (lf 10403045515)) (node (lf 8523341883) (lf 999887087736700942) (lf 8523341883) (lf 8523341883)) (lf 1908953) (lf 86869740339228)) (node (node (lf 14563877015) (lf 112158508154934) (lf 14563877015) (lf 14563877015)) (node (lf 13758980235) (lf 140748227035162) (lf 13758980235) (lf 13758980235)) (lf 3309881) (lf 6443139100)) (node (node (lf 56628540203047) (lf 1035930175722520634) (lf 56628540203047) (lf 56628540203047)) (node (lf 1777753) (lf 1153018272770555942) (lf 1777753) (lf 1777753)) (lf 3416479) (lf 837756398149779486)) (node (node (lf 62125695688749) (lf 117656066457686) (lf 62125695688749) (lf 62125695688749)) (node (lf 128108541313192) (lf 1153035866970128452) (lf 128108541313192) (lf 128108541313192)) (lf 8926298158) (lf 1035922480617537580)))) (node (node (node (node (lf 1597579) (lf 8321941550) (lf 1597579) (lf 1597579)) (node (lf 93696104730989123407855638) (lf 1144040757645852768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8389533805) (lf 8926167094)) (node (node (lf 927828394254614662) (lf 963872580610506804) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4228325425) (lf 1153043559927758862) (lf 4228325425) (lf 4228325425)) (lf 115457101795695841518534718) (lf 5637570588)) (node (node (lf 34636696870935) (lf 7516930102) (lf 34636696870935) (lf 34636696870935)) (node (lf 122609573945543) (lf 828759099197292592) (lf 122609573945543) (lf 122609573945543)) (lf 3490133) (lf 126452159528988)) (node (node (lf 15637815465) (lf 112158508269644) (lf 15637815465) (lf 15637815465)) (node (lf 69825498701903) (lf 7674701315354766327856) (lf 69825498701903) (lf 69825498701903)) (lf 117656804573212) (lf 86869740912670))) (node (node (node (lf 1171591) (lf 1035940071326973998) (lf 1171591) (lf 1171591)) (node (lf 855787295844155546) (lf 78074720927756) (lf 855787295844155546) (lf 855787295844155546)) (lf 7449927727) (lf 113258624057422)) (node (node (lf 1543675923) (lf 6443139124) (lf 1543675923) (lf 1543675923)) (node (lf 56630687948871) (lf 7674728321559367811092) (lf 56630687948871) (lf 56630687948871)) (lf 3227913) (lf 6711328796)) (node (node (lf 87421577519247) (lf 7896125300132025040954) (lf 87421577519247) (lf 87421577519247)) (node (lf 62128917192721) (lf 140750106132540) (lf 62128917192721) (lf 62128917192721)) (lf 3391845) (lf 86865042849822)) (node (node (lf 103915728511147) (lf 113258019897422) (lf 103915728511147) (lf 103915728511147)) (node (lf 122609909481630) (lf 122057602613296) (lf 122609909481630) (lf 122609909481630)) (lf 837756401169678366) (lf 1144008871808188460))) (node (node (node (lf 1384601) (lf 117654455762990) (lf 1384601) (lf 1384601)) (node (lf 8389107741) (lf 17181016076) (lf 8389107741) (lf 8389107741)) (lf 811059) (lf 8926494820)) (node (node (lf 711652314142883974) (lf 139646433361972) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 14027399365) (lf 6936768487716607623190) (lf 14027399365) (lf 14027399365)) (lf 3440941) (lf 927853678659469340)) (node (node (lf 88521290481808) (lf 8486466146488078221370) (lf 88521290481808) (lf 88521290481808)) (node (lf 65427317923927) (lf 140753058922600) (lf 65427317923927) (lf 65427317923927)) (lf 3482023) (lf 927828389891850270)) (node (node (lf 26941189316623) (lf 139646433230932) (lf 26941189316623) (lf 26941189316623)) (node (lf 108203214782563847118798918) (lf 122058407919676) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 927836090164428844) (lf 918828890305691692))) (node (node (node (lf 1155085) (lf 7517012014) (lf 1155085) (lf 1155085)) (node (lf 4228243487) (lf 91268994875406) (lf 4228243487) (lf 4228243487)) (lf 15638143161) (lf 94564040146972)) (node (node (lf 14563942553) (lf 113256140750902) (lf 14563942553) (lf 14563942553)) (node (lf 130306155323533) (lf 6936804518712649908250) (lf 130306155323533) (lf 130306155323533)) (lf 3473723) (lf 117654187327516)) (node (node (lf 92370185240710) (lf 9371981919621785370682) (lf 92370185240710) (lf 92370185240710)) (node (lf 14564384969) (lf 104464745218086) (lf 14564384969) (lf 14564384969)) (lf 3539325) (lf 7896125284738862252062)) (node (node (lf 11879678096) (lf 1144031961552912470) (lf 11879678096) (lf 11879678096)) (node (lf 892971) (lf 122059079008326) (lf 892971) (lf 892971)) (lf 9060614190) (lf 113254932578350))))) (node (node (node (node (node (lf 286739) (lf 139646432870446) (lf 286739) (lf 286739)) (node (lf 3959873587) (lf 8322318426) (lf 3959873587) (lf 3959873587)) (node (lf 811051) (lf 17181638744) (lf 811051) (lf 811051)) (lf 113258623778868)) (node (node (lf 1171471) (lf 139646433361966) (lf 1171471) (lf 1171471)) (node (lf 34638576082975) (lf 7674674275065304383502) (lf 34638576082975) (lf 34638576082975)) (lf 1007675) (lf 113254932529180)) (node (node (lf 50031738740763) (lf 6040485942) (lf 50031738740763) (lf 50031738740763)) (node (lf 1062962225558880396) (lf 104463939911706) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3408193) (lf 7516930076)) (node (node (lf 3288670247) (lf 927853679464792140) (lf 3288670247) (lf 3288670247)) (node (lf 12765696389844702937114) (lf 8191291208715307974694) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3473791) (lf 927828392979054622))) (node (node (node (lf 106501) (lf 102260621656110) (lf 106501) (lf 106501)) (node (lf 11511025036863824265240) (lf 8322416740) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 7315693613) (lf 102263507779642)) (node (node (lf 5436219409) (lf 1144016568389681204) (lf 5436219409) (lf 5436219409)) (node (lf 175925887434800) (lf 10738630676) (lf 175925887434800) (lf 175925887434800)) (lf 140754603065534) (lf 126450682724380)) (node (node (lf 52228882882575) (lf 8322285622) (lf 52228882882575) (lf 52228882882575)) (node (lf 8191291231262545068174) (lf 11812470832) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3440987) (lf 774706000950558750)) (node (node (lf 3154468899) (lf 112158508449868) (lf 3154468899) (lf 3154468899)) (node (lf 69825364451407) (lf 7674728336952530599984) (lf 69825364451407) (lf 69825364451407)) (lf 9060712476) (lf 94561490026540))) (node (node (node (lf 1187975) (lf 963883575726948398) (lf 1187975) (lf 1187975)) (node (lf 4094124077) (lf 10738565132) (lf 4094124077) (lf 4094124077)) (lf 16040911055) (lf 9060614228)) (node (node (lf 46732801187861) (lf 1144031961552699444) (lf 46732801187861) (lf 46732801187861)) (node (lf 127008023044291) (lf 17181081620) (lf 127008023044291) (lf 127008023044291)) (lf 3326223) (lf 918836583665713180)) (node (node (lf 122608365592731) (lf 918836586887086138) (lf 122608365592731) (lf 122608365592731)) (node (lf 114912791199888) (lf 140750240350270) (lf 114912791199888) (lf 114912791199888)) (lf 3408231) (lf 86869740470302)) (node (node (lf 103915728511117) (lf 1035941172315209806) (lf 103915728511117) (lf 103915728511117)) (node (lf 193520556818520) (lf 1153024871048380472) (lf 193520556818520) (lf 193520556818520)) (lf 86870479028254) (lf 94566321913900))) (node (node (node (lf 1006739467) (lf 6443188270) (lf 1006739467) (lf 1006739467)) (node (lf 1548474) (lf 6936651389728249266190) (lf 1548474) (lf 1548474)) (lf 8523800631) (lf 139646903238768)) (node (node (lf 1677910037) (lf 102261292744758) (lf 1677910037) (lf 1677910037)) (node (lf 1663051) (lf 104463671476246) (lf 1663051) (lf 1663051)) (lf 3440943) (lf 113255738097692)) (node (node (lf 11476983971) (lf 102262098313274) (lf 11476983971) (lf 11476983971)) (node (lf 103367511432038939215151126) (lf 103365099356196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3506547) (lf 1035914782559354910)) (node (node (lf 91277957943850287122169894) (lf 139646433362004) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130857387475110) (lf 17181425726) (lf 130857387475110) (lf 130857387475110)) (lf 8925904942) (lf 94564711612460)))) (node (node (node (node (lf 1335429) (lf 5637586990) (lf 1335429) (lf 1335429)) (node (lf 11363464596172608782372) (lf 139646433362010) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1941707) (lf 8926396468)) (node (node (lf 81605370723237347941498886) (lf 117653515976756) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 69823216607263) (lf 1153025967741452302) (lf 69823216607263) (lf 69823216607263)) (lf 1711436586065690684) (lf 7516569628)) (node (node (lf 102264984453258) (lf 117654187327542) (lf 102264984453258) (lf 102264984453258)) (node (lf 44535523106831) (lf 1153043560733065242) (lf 44535523106831) (lf 44535523106831)) (lf 3342663) (lf 126450683084828)) (node (node (lf 11342766245) (lf 112158508220492) (lf 11342766245) (lf 11342766245)) (node (lf 53332690034775) (lf 7010591507102250238000) (lf 53332690034775) (lf 53332690034775)) (lf 9060073500) (lf 86869740781598))) (node (node (node (lf 1220741) (lf 102262903357486) (lf 1220741) (lf 1220741)) (node (lf 94905178124558541550600218) (lf 139646433460336) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1957999) (lf 112159112298572)) (node (node (lf 14026940559) (lf 112156629106740) (lf 14026940559) (lf 14026940559)) (node (lf 1613893) (lf 1153018271562596372) (lf 1613893) (lf 1613893)) (lf 2105598) (lf 102258474139676)) (node (node (lf 105014166282395) (lf 139646433263670) (lf 105014166282395) (lf 105014166282395)) (node (lf 8781650092016033906830) (lf 972878685319921720) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3318163) (lf 7895981169550786134046)) (node (node (lf 12550774955) (lf 963883575995449422) (lf 12550774955) (lf 12550774955)) (node (lf 52232641437727) (lf 108863462883376) (lf 52232641437727) (lf 52232641437727)) (lf 86870344499230) (lf 963864884029014060))) (node (node (node (lf 1187973) (lf 1144027563506122798) (lf 1187973) (lf 1187973)) (node (lf 68723570860085) (lf 6936804511016068513804) (lf 68723570860085) (lf 68723570860085)) (lf 13577312605488510992464) (lf 8926298208)) (node (node (lf 47832447049751) (lf 139646433181748) (lf 47832447049751) (lf 47832447049751)) (node (lf 8486466157489704943750) (lf 846764700942696470) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 3277079) (lf 102260621656092)) (node (node (lf 8191210140627843104918) (lf 927843785336537146) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6107603027) (lf 140751448309840) (lf 6107603027) (lf 6107603027)) (lf 3391851) (lf 927828389891833886)) (node (node (lf 8707655931444491223180) (lf 117654187327572) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 843875) (lf 1153035866164822072) (lf 843875) (lf 843875)) (lf 86870479208478) (lf 94564442882092))) (node (node (node (lf 9597722763) (lf 8322236462) (lf 9597722763) (lf 9597722763)) (node (lf 4228341815) (lf 846764700405825550) (lf 4228341815) (lf 4228341815)) (lf 2105577) (lf 86865042718748)) (node (node (lf 10268893333) (lf 927853678659469366) (lf 10268893333) (lf 10268893333)) (node (lf 6107521091) (lf 855771900465889306) (lf 6107521091) (lf 6107521091)) (lf 3359031) (lf 1144027563506122780)) (node (node (lf 88255274378863047984037892) (lf 102262098362426) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 122060287959190) (lf 8191291207615796346916) (lf 122060287959190) (lf 122060287959190)) (lf 3219847) (lf 7527109338470707314718)) (node (node (lf 91277957943849737030778894) (lf 117656066408534) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62129454227497) (lf 114362363281476) (lf 62129454227497) (lf 62129454227497)) (lf 113258623778862) (lf 94565517000748)))) (node (node (node (node (lf 1335431) (lf 6711328814) (lf 1335431) (lf 1335431)) (node (lf 31339772698647) (lf 139646433263712) (lf 31339772698647) (lf 31339772698647)) (lf 1663147) (lf 139646903238708)) (node (node (lf 7600770206283894702214) (lf 8321941556) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 139650796044446) (lf 1153035863346249742) (lf 139650796044446) (lf 139650796044446)) (lf 14093884496544902529086) (lf 102258474123292)) (node (node (lf 33537050976269) (lf 1144031961552699446) (lf 33537050976269) (lf 33537050976269)) (node (lf 100949364581849158054887438) (lf 140748495519780) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 3457359) (lf 8322318364)) (node (node (lf 11879653541) (lf 963882478765523020) (lf 11879653541) (lf 11879653541)) (node (lf 53332690001999) (lf 103365904662576) (lf 53332690001999) (lf 53332690001999)) (lf 9060139036) (lf 86869740830750))) (node (node (node (lf 188423) (lf 963882476215304238) (lf 188423) (lf 188423)) (node (lf 103916399583387) (lf 855780692867924016) (lf 103916399583387) (lf 103916399583387)) (lf 7584210991) (lf 113258758094926)) (node (node (lf 11879587985) (lf 113257214492724) (lf 11879587985) (lf 11879587985)) (node (lf 112163408068740) (lf 103364025614356) (lf 112163408068740) (lf 112163408068740)) (lf 3547567) (lf 117653515976732)) (node (node (lf 105014166282383) (lf 139646433361974) (lf 105014166282383) (lf 105014166282383)) (node (lf 62128917192783) (lf 855787294031331388) (lf 62128917192783) (lf 62128917192783)) (lf 3473761) (lf 774706005648179230)) (node (node (lf 90673421238059478307651620) (lf 9371909873022863589454) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 140202699579551) (lf 1153035865627951152) (lf 140202699579551) (lf 140202699579551)) (lf 86870478733342) (lf 1035922479140683820))) (node (node (node (lf 1253521) (lf 8322187310) (lf 1253521) (lf 1253521)) (node (lf 8389107765) (lf 104463000387596) (lf 8389107765) (lf 8389107765)) (lf 13577312604388730732592) (lf 8322285573)) (node (node (lf 118207768879251) (lf 8322318388) (lf 118207768879251) (lf 118207768879251)) (node (lf 7047159881) (lf 140748227002390) (lf 7047159881) (lf 7047159881)) (lf 3227943) (lf 102262098051100)) (node (node (lf 88521290481808) (lf 102262903570490) (lf 88521290481808) (lf 88521290481808)) (node (lf 1531272257522515988) (lf 15570567272) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3408241) (lf 1144001175226843166)) (node (node (lf 26941189349415) (lf 6711672916) (lf 26941189349415) (lf 26941189349415)) (node (lf 13134568224772871192612) (lf 1153025970828460092) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 1144001175831429150) (lf 837764095402262572))) (node (node (node (lf 11476787339) (lf 8322285614) (lf 11476787339) (lf 11476787339)) (node (lf 4228309039) (lf 140748226936846) (lf 4228309039) (lf 4228309039)) (lf 17248887001) (lf 94561490010140)) (node (node (lf 10805780629) (lf 113255335444534) (lf 10805780629) (lf 10805780629)) (node (lf 1679437) (lf 1153012774407028762) (lf 1679437) (lf 1679437)) (lf 3359035) (lf 7516880924)) (node (node (lf 88858040197222780681601030) (lf 102262098395194) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53332287348821) (lf 101166210285606) (lf 53332287348821) (lf 53332287348821)) (lf 3441021) (lf 837756398820868126)) (node (node (lf 7583703087) (lf 1144031961552781398) (lf 7583703087) (lf 7583703087)) (node (lf 909421) (lf 122058944790596) (lf 909421) (lf 909421)) (lf 126452763508782) (lf 94566322405420)))) (node (node (node (node (lf 1335443) (lf 139646432886830) (lf 1335443) (lf 1335443)) (node (lf 93696104730988573316399126) (lf 8322416736) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 7584194637) (lf 8926298166)) (node (node (lf 1187857) (lf 102260621656116) (lf 1187857) (lf 1187857)) (node (lf 1441185969646010416) (lf 720660612706942996) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 141304358887647) (lf 117653515960348)) (node (node (lf 52228882915351) (lf 8322236470) (lf 52228882915351) (lf 52228882915351)) (node (lf 114912858267791) (lf 846773497706807344) (lf 114912858267791) (lf 114912858267791)) (lf 3424599) (lf 8322416668)) (node (node (lf 8560118009301034123428) (lf 112158508318796) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 53332689936415) (lf 7969849220534656024624) (lf 53332689936415) (lf 53332689936415)) (lf 8926216220) (lf 1035914784036143134))) (node (node (node (lf 1237127) (lf 112157702848558) (lf 1237127) (lf 1237127)) (node (lf 103366643761306) (lf 720657313635139596) (lf 103366643761306) (lf 103366643761306)) (lf 8523735119) (lf 113258624155726)) (node (node (lf 1812127763) (lf 117653784674356) (lf 1812127763) (lf 1812127763)) (node (lf 98530627489893313900199942) (lf 7674737328758622568468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3195149) (lf 126450682740764)) (node (node (lf 105014032031895) (lf 918836584605384762) (lf 105014032031895) (lf 105014032031895)) (node (lf 101553901283135817486237712) (lf 936853186835775550) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3424613) (lf 927828389891784734)) (node (node (lf 97318390292621) (lf 1144027563506221134) (lf 97318390292621) (lf 97318390292621)) (node (lf 139652943757470) (lf 17181311024) (lf 139652943757470) (lf 139652943757470)) (lf 918821194462494750) (lf 927836086473228332))) (node (node (node (lf 1646745) (lf 1035945568885194798) (lf 1646745) (lf 1646745)) (node (lf 68723570810925) (lf 1153043559793541132) (lf 68723570810925) (lf 68723570810925)) (lf 679987) (lf 139646903238756)) (node (node (lf 7895918115861830975622) (lf 139646433460276) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 14564270277) (lf 96767089967126) (lf 14564270277) (lf 14564270277)) (lf 3457325) (lf 963882476215304220)) (node (node (lf 10805772432) (lf 963872582355566650) (lf 10805772432) (lf 10805772432)) (node (lf 52232775720983) (lf 7674593222366639472676) (lf 52232775720983) (lf 52232775720983)) (lf 3539313) (lf 963857187447685150)) (node (node (lf 34637904994319) (lf 7517012052) (lf 34637904994319) (lf 34637904994319)) (node (lf 108203214782563847118798886) (lf 17181409340) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 94566926254124) (lf 927836087949836332))) (node (node (node (lf 80999653353768227677749252) (lf 8322318382) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8523341871) (lf 1153012773601722382) (lf 8523341871) (lf 8523341871)) (lf 140753059381432) (lf 94564711235612)) (node (node (lf 1269787) (lf 113256409186358) (lf 1269787) (lf 1269787)) (node (lf 1062963875027697860) (lf 101165404979226) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3506491) (lf 117655261069340)) (node (node (lf 1035920284480454790) (lf 102262903799866) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564384921) (lf 8191210143922015158310) (lf 14564384921) (lf 14564384921)) (lf 3359103) (lf 918821191442595870)) (node (node (lf 11879645328) (lf 1144031961553010774) (lf 11879645328) (lf 11879645328)) (node (lf 909411) (lf 118761215164496) (lf 909411) (lf 909411)) (lf 8926494766) (lf 5637570606))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 102258474139694) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538930286613) (lf 126451354222682) (lf 33538930286613) (lf 33538930286613)) (node (lf 614443) (lf 1153043564893814872) (lf 614443) (lf 614443)) (lf 8926216244)) (node (node (lf 43433863667727) (lf 139646433460270) (lf 43433863667727) (lf 43433863667727)) (node (lf 69823216705583) (lf 103363622961166) (lf 69823216705583) (lf 69823216705583)) (lf 208915598884972) (lf 117653515911196)) (node (node (lf 86871821664394) (lf 7516880950) (lf 86871821664394) (lf 86871821664394)) (node (lf 1062963875027648652) (lf 114359544709146) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3473729) (lf 8322236444)) (node (node (lf 7046766631) (lf 927853679867445324) (lf 7046766631) (lf 7046766631)) (node (lf 12765696388194831515674) (lf 1153035864956862502) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3506559) (lf 86867459080222))) (node (node (node (lf 172037) (lf 102261024309294) (lf 172037) (lf 172037)) (node (lf 12416516248) (lf 126452159610982) (lf 12416516248) (lf 12416516248)) (lf 8389501005) (lf 102263641997370)) (node (node (lf 9731956877) (lf 927853678659469364) (lf 9731956877) (lf 9731956877)) (node (lf 4765294659) (lf 6936768486617095995412) (lf 4765294659) (lf 4765294659)) (lf 140754602934462) (lf 7516618780)) (node (node (lf 10551960982613777399822) (lf 139646433230902) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8781587041621250719886) (lf 999895885037682736) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3473755) (lf 7527046288075924013086)) (node (node (lf 3959808043) (lf 1144026463994871884) (lf 3959808043) (lf 3959808043)) (node (lf 52232909873183) (lf 107763951239216) (lf 52232909873183) (lf 52232909873183)) (lf 774706006386376734) (lf 94561624244268))) (node (node (node (lf 1253511) (lf 113255738097710) (lf 1253511) (lf 1253511)) (node (lf 4094124061) (lf 140748226920460) (lf 4094124061) (lf 4094124061)) (lf 17114718415) (lf 9060483162)) (node (node (lf 83417800140907063963435012) (lf 6443188276) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 127008023109831) (lf 720660612841160726) (lf 127008023109831) (lf 127008023109831)) (lf 3195157) (lf 927843783054671900)) (node (node (lf 105014031999119) (lf 9371864826031473524794) (lf 105014031999119) (lf 105014031999119)) (node (lf 114912791167120) (lf 13154648132) (lf 114912791167120) (lf 114912791167120)) (lf 3424615) (lf 1144001175226794014)) (node (node (lf 130304812916909) (lf 113258020077646) (lf 130304812916909) (lf 130304812916909)) (node (lf 193520556818512) (lf 104465953177656) (lf 193520556818512) (lf 193520556818512)) (lf 86870479077406) (lf 837764092583657516))) (node (node (node (lf 1812045835) (lf 6711623726) (lf 1812045835) (lf 1812045835)) (node (lf 12685099180) (lf 720660612304289806) (lf 12685099180) (lf 12685099180)) (lf 7986798679) (lf 139647037456496)) (node (node (lf 3825410071) (lf 1035930175722176566) (lf 3825410071) (lf 3825410071)) (node (lf 5302231115) (lf 1153035863883120662) (lf 5302231115) (lf 5302231115)) (lf 3457327) (lf 113256140750876)) (node (node (lf 1351717) (lf 102262903619642) (lf 1351717) (lf 1351717)) (node (lf 103367511432038389123694614) (lf 7674701308757696561188) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3252619) (lf 86868935229470)) (node (node (lf 91277957880799342247591950) (lf 117654187360342) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1908841) (lf 1153043563148984382) (lf 1908841) (lf 1908841)) (lf 8925921326) (lf 94565516918828)))) (node (node (node (node (lf 1597573) (lf 117653515976750) (lf 1597573) (lf 1597573)) (node (lf 11363464596172608782356) (lf 139646433460314) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1941675) (lf 8321925125)) (node (node (lf 81605370723245044522893318) (lf 6040240180) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 140200551866527) (lf 7305793436785970806798) (lf 140200551866527) (lf 140200551866527)) (lf 1711436586065690684) (lf 8321875996)) (node (node (lf 15944730714125) (lf 1035945568885194806) (lf 15944730714125) (lf 15944730714125)) (node (lf 52232238784527) (lf 792723705108496420) (lf 52232238784527) (lf 52232238784527)) (lf 3457357) (lf 7516979228)) (node (node (lf 11879653543) (lf 963882476483821644) (lf 11879653543) (lf 11879653543)) (node (lf 53332690034767) (lf 7674674293757002055728) (lf 53332690034767) (lf 53332690034767)) (lf 8925904924) (lf 963857189192777758))) (node (node (node (lf 1351813) (lf 1144016568389681198) (lf 1351813) (lf 1351813)) (node (lf 94905178115550791936065562) (lf 936826794463068174) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 7584211047) (lf 112159246516300)) (node (node (lf 10805715085) (lf 112157702848564) (lf 10805715085) (lf 10805715085)) (node (lf 55531042086981) (lf 6936804515414115024916) (lf 55531042086981) (lf 55531042086981)) (lf 3162371) (lf 112155286749212)) (node (node (lf 122606352326811) (lf 126451354222646) (lf 122606352326811) (lf 122606352326811)) (node (lf 1712209) (lf 12349341752) (lf 1712209) (lf 1712209)) (lf 3375457) (lf 774706003366477854)) (node (node (lf 11611234443) (lf 963883576398102606) (lf 11611234443) (lf 11611234443)) (node (lf 69825364353055) (lf 1153030368069730352) (lf 69825364353055) (lf 69825364353055)) (lf 86870478716958) (lf 94564040163372))) (node (node (node (lf 1253509) (lf 6443139118) (lf 1253509) (lf 1253509)) (node (lf 68723570860061) (lf 101164465455116) (lf 68723570860061) (lf 68723570860061)) (lf 13577312605488510992432) (lf 126452897726560)) (node (node (lf 84022336846697872777953286) (lf 7516979252) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4899528773) (lf 855771900197453846) (lf 4899528773) (lf 4899528773)) (lf 3293463) (lf 102261024309276)) (node (node (lf 8191210140627843104910) (lf 102261024522298) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 6107619411) (lf 14496825432) (lf 6107619411) (lf 6107619411)) (lf 3457387) (lf 86867861471262)) (node (node (lf 8707709976289488486540) (lf 6443188308) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57731139018789) (lf 122058139484216) (lf 57731139018789) (lf 57731139018789)) (lf 86870345089054) (lf 94564711317548))) (node (node (node (lf 10403029131) (lf 139646433181742) (lf 10403029131) (lf 10403029131)) (node (lf 4228341807) (lf 855771899660582926) (lf 4228341807) (lf 4228341807)) (lf 2105561) (lf 918821190502694940)) (node (node (lf 10805780631) (lf 963882476215304246) (lf 10805780631) (lf 10805780631)) (node (lf 13893214411) (lf 10738679834) (lf 13893214411) (lf 13893214411)) (lf 3408183) (lf 117653516222492)) (node (node (lf 92370051022980) (lf 102262903668794) (lf 92370051022980) (lf 92370051022980)) (node (lf 999917878962077846) (lf 6936768496512700645414) (lf 999917878962077846) (lf 999917878962077846)) (lf 3375485) (lf 7600896314765679738910)) (node (node (lf 1450033) (lf 1144031961552732246) (lf 1450033) (lf 1450033)) (node (lf 15638257865) (lf 8191291225207982391364) (lf 15638257865) (lf 15638257865)) (lf 8926265390) (lf 94566322307116)))) (node (node (node (node (lf 1204363) (lf 126450682740782) (lf 1204363) (lf 1204363)) (node (lf 34638307581975) (lf 126451354222688) (lf 34638307581975) (lf 34638307581975)) (lf 130857723052202) (lf 102263507337270)) (node (node (lf 927820697673220230) (lf 139646432886836) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 17047216286) (lf 122055320911886) (lf 17047216286) (lf 17047216286)) (lf 14093884496544902398014) (lf 112155286732828)) (node (node (lf 1302559) (lf 6443188278) (lf 1302559) (lf 1302559)) (node (lf 100949364644899552838074382) (lf 11141382182) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3244369) (lf 139646433263644)) (node (node (lf 12416524453) (lf 9371909871923351961676) (lf 12416524453) (lf 12416524453)) (node (lf 69825498701911) (lf 8191201142220318539824) (lf 69825498701911) (lf 69825498701911)) (lf 102263641554972) (lf 86868935573534))) (node (node (node (lf 319495) (lf 112156226453550) (lf 319495) (lf 319495)) (node (lf 104466222637226) (lf 936845486160740400) (lf 104466222637226) (lf 104466222637226)) (lf 8523735143) (lf 113258623926350)) (node (node (lf 14027071633) (lf 113258019799092) (lf 14027071633) (lf 14027071633)) (node (lf 112163609419908) (lf 1153024868632461332) (lf 112163609419908) (lf 112163609419908)) (lf 3383707) (lf 6040240156)) (node (node (lf 122606352326799) (lf 139646433460278) (lf 122606352326799) (lf 122606352326799)) (node (lf 62127843434513) (lf 12617777212) (lf 62127843434513) (lf 62127843434513)) (lf 3490145) (lf 9371720695450234617886)) (node (node (lf 90673421238059478307651596) (lf 113256140849230) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 140202699514015) (lf 118759067680816) (lf 140202699514015) (lf 140202699514015)) (lf 837756396002066437) (lf 94565516558380))) (node (node (node (lf 1384593) (lf 117653784674350) (lf 1384593) (lf 1384593)) (node (lf 4094009373) (lf 114358605185036) (lf 4094009373) (lf 4094009373)) (lf 974931) (lf 139647037456480)) (node (node (lf 118208171548823) (lf 126452159529012) (lf 118208171548823) (lf 118208171548823)) (node (lf 13490512069) (lf 91269531746326) (lf 13490512069) (lf 13490512069)) (lf 3260711) (lf 102262903357468)) (node (node (lf 10805821592) (lf 963872580879171642) (lf 10805821592) (lf 10805821592)) (node (lf 1531270608053633044) (lf 2097312) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3441009) (lf 837756396002263070)) (node (node (lf 26941189349391) (lf 7516979284) (lf 26941189349391) (lf 26941189349391)) (node (lf 1892455) (lf 114361826410556) (lf 1892455) (lf 1892455)) (lf 94566925844524) (lf 8486340038001930223660))) (node (node (node (lf 13624270987) (lf 139646433230894) (lf 13624270987) (lf 13624270987)) (node (lf 4228309023) (lf 7674584203072756809742) (lf 4228309023) (lf 4228309023)) (lf 17248886969) (lf 94561624227868)) (node (node (lf 14563877013) (lf 963883575726948406) (lf 14563877013) (lf 14563877013)) (node (lf 12249124497688531386436) (lf 6936768489915630878746) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 3391803) (lf 8322187292)) (node (node (lf 88859811120682653817520134) (lf 1035930176393625658) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48934106603593) (lf 103365233573926) (lf 48934106603593) (lf 48934106603593)) (lf 3473789) (lf 8486340030305348829214)) (node (node (lf 7583703085) (lf 117655261184086) (lf 7583703085) (lf 7583703085)) (node (lf 893027) (lf 1153035867104346182) (lf 893027) (lf 893027)) (lf 126452897726510) (lf 1144008871808729132)))) (node (node (node (node (lf 1597587) (lf 927843783054671918) (lf 1597587) (lf 1597587)) (node (lf 3825655861) (lf 139646433362016) (lf 3825655861) (lf 3825655861)) (lf 7584194605) (lf 126452763508790)) (node (node (lf 1140973581) (lf 102261024309300) (lf 1140973581) (lf 1140973581)) (node (lf 1441185969646010416) (lf 792721505279934484) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 141304358887615) (lf 6040223772)) (node (node (lf 34636696870927) (lf 139646433181750) (lf 34636696870927) (lf 34636696870927)) (node (lf 113813078204559) (lf 855780696961564720) (lf 113813078204559) (lf 113813078204559)) (lf 3473751) (lf 139646433361948)) (node (node (lf 1400875) (lf 1144026463994642508) (lf 1400875) (lf 1400875)) (node (lf 69825498701855) (lf 104465416306736) (lf 69825498701855) (lf 69825498701855)) (lf 9060483100) (lf 86869741010974))) (node (node (node (lf 1368199) (lf 112158508154926) (lf 1368199) (lf 1368199)) (node (lf 104466155389082) (lf 720660612170072076) (lf 104466155389082) (lf 104466155389082)) (lf 8523735087) (lf 1144027564110495822)) (node (node (lf 10134659219) (lf 117654187327540) (lf 10134659219) (lf 10134659219)) (node (lf 118211393167559) (lf 114359142055956) (lf 118211393167559) (lf 118211393167559)) (lf 3244301) (lf 7516635164)) (node (node (lf 122606218076311) (lf 918836585008037946) (lf 122606218076311) (lf 122606218076311)) (node (lf 114912858316945) (lf 972881983854805054) (lf 114912858316945) (lf 114912858316945)) (lf 3457381) (lf 86867458768926)) (node (node (lf 103915728511141) (lf 113257214640206) (lf 103915728511141) (lf 103915728511141)) (node (lf 139652943691934) (lf 1153043562209460272) (lf 139652943691934) (lf 139652943691934)) (lf 927828393717252126) (lf 963864884029063212))) (node (node (node (lf 1646761) (lf 117655261069358) (lf 1646761) (lf 1646761)) (node (lf 68723570810909) (lf 7674512145478718750734) (lf 68723570810909) (lf 68723570810909)) (lf 13651140118577370775602) (lf 126452763689062)) (node (node (lf 963853893275631750) (lf 918836583665713206) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 15638012101) (lf 101165136543766) (lf 15638012101) (lf 15638012101)) (lf 3522861) (lf 112156226453532)) (node (node (lf 2617548835) (lf 9371909862027747311674) (lf 2617548835) (lf 2617548835)) (node (lf 48934106488855) (lf 6936768495413189017636) (lf 48934106488855) (lf 48934106488855)) (lf 3359091) (lf 86867458834462)) (node (node (lf 25841409253391) (lf 126451354222676) (lf 25841409253391) (lf 25841409253391)) (node (lf 108203214782563297027211302) (lf 1153043563014766652) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 94566926286892) (lf 927836089560449068))) (node (node (node (lf 81000834017446539126980612) (lf 126451354222638) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8523341855) (lf 6936768483318561112078) (lf 8523341855) (lf 8523341855)) (lf 1024123) (lf 94565516541980)) (node (node (lf 50029859676187) (lf 113257214492726) (lf 50029859676187) (lf 50029859676187)) (node (lf 936861435992506508) (lf 7010609509406131847194) (lf 936861435992506508) (lf 936861435992506508)) (lf 3522875) (lf 117656066375708)) (node (node (lf 126455112851590) (lf 1144016568390123578) (lf 126455112851590) (lf 126455112851590)) (node (lf 119311374549144) (lf 1153025969352065062) (lf 119311374549144) (lf 119311374549144)) (lf 3383707) (lf 918821193724297246)) (node (node (lf 97318323159184) (lf 7516979290) (lf 97318323159184) (lf 97318323159184)) (node (lf 909387) (lf 122059750096976) (lf 909387) (lf 909387)) (lf 139646903238702) (lf 6442876974))))))
set_option maxRecDepth 524288 in
private def p16163 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14ee2408cb28a6f121460c448d806a26d21edc48118750f462418c88857b11fc24640f181e2089a116c435189105de240853682db065c113416b890a08b2063c3cb07a1009e01380c681a70f341ed4029805205b203fc02902d50096012807e80fb009403e40d1806a0342067c03501a5022601a80ce806700cc044408d80660232045c0330115023e019808e806f00dc0bb4175806e05d201cc0390579125e240849687bb0f341ee45398ae614ea25cc57f0971142e2bf854289db15fc27644d78aa2135a26ac56709a9132e2b384ca89d7142c27544df8a16137a268c50b09a1146e29c851a8a2314e428844098ab6102228cc55b0ab113a62b484e88a1b15a428c45018a021432003c56b000d117e2b2845e8973157c22f40438972010a114c485045108c6242823084571214115422f890a08ba243c47f090d126e240849a870b120c1c2438989060e221c0c48307010e0e2418382870f120c1c343d587960f52071c03d01c505f601f817c830300fc0c042cd80820b32164c04105910b2e02082ca82ff00fc0bf40c9805a032204bc03b012d026e01d809a92cf00b461440dd807a037206fc03d01bd038601e80e0813300ec04c40938076024a04ac03b0129020e015808281b700f406d416f805e05ba158c03105610ad601882b4856700c415942b780620ada257c47f183901de23f8966800f12bc0034075812601d403b84168feb1fd40fa81f70f711fd644181f10fe92e2e5b78b8b042a2b6a4b3c483090a259a65ac42502d206d2659c43b08c2126a511c3cb079a288a658ca8d03b62dfa5a3cb47079e2c4207dc0fb02b932be1778328995b0df41b74cab95de2b4408c8a70995300440098106891f11fc2474c83879a10ec2348ca88ae3320c2b84ca982e60f7224ac47f0929329e62681e4994b1084244c47f091113762ad84dc99470bac6084ca188d630aa606cc0d054131a60d38c0e891711fc2454c19834e30620ddc1bb082d30ee1a783a3070512562448c3b092914562ad851494870e8c24944f59486043c575448f891e13d229ec57b096a0a7a26dc47f18d212221e9c169079610940f881a104a20f4c0da853d0ad2136a64fc201043e086264ec4e709f513862bf84e08a8f28a428145218a4215fc29783c28a27151c2b485128a7f156c29f44bb8ace12ec02145178a2e010a2b6c53d0ad215d22b0c5730ac2117a263c56d098d26d605d80d0935f26bc1c6838f072226d24d7c9af13860e844fa49af87460e944d743ab936e0eac4f349ef93de0e544de49ad872e0e6c4d64c9b8406081444a4c9984ae1f122b1c5690ac6117a475c27304f223aa25ec56d0979325e05b815c8a2f145c25d4c9581f2057228bc5670a2d134e2b384d28217303414f41098216005c0844c7198e23042649c0b702b601741a34c9184b62cda246c42904b2123227fc4ff0a1614aa647c44309490876235821c991b02d40ad451d8ad21472645c50b09fd15f6170836e8a93156c2a444958afa13d4240849508b208a2621c531078930b6514856e981f12141368c4284e312141388105181e08ac2038c2c99130d3c1c68380990f121408283930709303e1388c0e990b04bc0ab4c51883e3142641c5730a61311e1e68c469903118421b8492843b033410e4c7f85760f6a296c3e9089d13ce29684f298fb12dc249454f8862124a204c54f0811311623f8463092d12c62588570896f15f425b856f188931ee2bf852098f309d45a144998902126263bc47f085209640f8848d18eb0a8c639c5710ae6141229bc465092d12ce259853698e30fe424340e38186038a637c521096e14bc1e3436586ea0d925bec17304ea2df20fdc28f095507e60fd805703f131b621f848108ca0a2c24a4c6b8902121c634cc4f18cf1204230843709290f7e1e683de98cb111416383e48a9b0bbc61b454b896e152c20444e3881207942a6857309c514a625985288a4715cc29142f385e60bc40114c6389260d161a2852298c307dc22745839896160a62fc5770a1f156c2874c5d889e316e2b885730aa931660ac8552986f10ac61b4c57890215f425b856f090d31562188c5389021252628c1f708a1313e61d857c989b1394625c5690a8d31260d081f303c9311e15d83de988b120c2454c43840a08a2620c34b06c5124e2408492987f069c0fa81e4987b148461dc57f0add139e2ad84e682f700fc0bd418d805e06340b0816e987300fc0c7817a819700b40654c37835a105a61ac44505de105a619cb2709422ca2040c02b010130c60c6803f02c205f2617c03f031e05fa247c4b70ade123a616c45d070d30ae615848f0ade12dc27a855f0452101422f4c2b87ee0fec22f82290ac615a427c4c29817e0322613c05506fd1c6638c8a06945315fc27a4345896216021a0c34100b20d12497c2c300451c66514892f096e15bc38c8a26982b087c150492f872215f44978c14984b0dd41e14c238996159c2614c21890210f4175849308ae0e02284c589054612d625a8508983f055c59b471989021c642454c1d88520974244492f88ca24ba60dc58109ef15cc27b4c19840608a238cc25b0e31305e24085210a4612dc258856f0b02121c1fa8492982b1204249887f887e21fa609c105034e0e0c22e82309823120c1a68380981f120c082822c981b140c0acc57f0af9055e0ab805502b1) (q (ReplayFast.packedGroup 6 0x12ac2a884470d0a1a2c34782eb071e0cd420d84870aee15e428a84b306260f0c15c837306d515f65908b3d05362caa2a8c42d0955151e2bb8519089913062318a42864b1a2c19284310982124c2c084b1060e1a3a29cc3930789140620f8c6089a714fc29340c7818e0bdc2888540898f32e460944c58a8e0a7a260c3910d1112fe20d8ce8897b14e42aa44a982b2314a1bfc431072215442494361849e1222195c3e9018d0c962328682860f106c24342ff849a12220cdc2490911066638c8a1681ab03541b6418f80da029c049403980721404262418388161044180415f860e103417f40e3836208f205cc2e306910236192832a80ff110c2554025811a2d6403f802503ea15a40b64025811a038c012830900fe3344165815f068e02e40568baf06222a0a0afc025066a02345a64025811a009417a8339169a15a41a040e380b2017c0fe8b28805302e41a44025811a01fc014802480cf02cc1a34029965202c40148b4d07822d440fe805f00b60dfa014c0b103f207f40f581bd00be111c17d8348804b0234012833b16522d342b481ea804b023403f83610052291c0128a7480c7016c68c4005811200140ba402580ca018c04584c1097a00940d981f880c7045c090812515e6038c56a4029811a291c05581fd0332063c0ca819b030607e40d9808d16b62c5458c8b33005212fc012806300ce025c0498af3088e0504254402989a613540af802886c32ca4046c07f19a215f42b484a70f52016404e80b5015e02a41658361066a0ce4263808d108621141cc873c811b2a6c5df8a5d03ea07dc032808c898f01fc2be8569094e1ea405a80a919a20164165836106720cd4057809d022e04b454a8b0d177e29740fb8a9b00d2131c6954a9580fe15a43d480b502da210e0fa8bbc86c3300c54a8bb517ee07d4188884507320d8439e813115cd1ea607d85690afa01fc5e687a9177207d46018c07066a21141ba8842979b07f40cc819b08f92ee62be856900fe1ea40fa816c95eb111c6574ac98816104418147a9977e2ee41e08bb48afb15a405b834700ba05720b6c16d071a0e54423416d90ae0e3c422407f8ad2129c5ab807f192602dc098834705b215f203fcb5700fe07dc0fa81ef0946104c20584a70ad2334457a8c030f5234fc0ab813115ce2b241c78c3110222e1c10a8bcd01f205b23d4c7a9071e1eba57acb5700fe07dc0fa81ef0946104c20584a70ad2334419a87a91a7e2b2613581570d0a0a3c0968131103e30c44058247108e040c5648ceb15ea08545148503054134fe0e680af02ae03ec098836c9a7b017c02b834680ff2ef401bcd3b16ad00a6014807f07d2087c01b4d3b816a07f402d815c9a7302bc07d4d35883634d20f5c0b9068e017c0fe41a99a0231cc0d2c41b01470954244400785a6112c0f281eb034a06a405180069a6f146428342fb85f20bec20b408d811a131e01280d1897a1302013c027098e0342046c0650119306e6298c1b045124be1b6836b01b224ba69acc5d090d0836100821f041934ce45182450f891f6612882430fb134c61a7834b13a534be1fa8c529a5b11641144d2b80d2022a694c0ab00e903de07b80ca9a4f06b411d4d25989e122a04cc0a90131132601384c7898e1322039c073020d29be08c8a6e9a47087c100820f818a083a690c3311325347e11d841309490f5621183d49a3b080c121822a9a3709dc28b4d1980aa07f268bc43f10e53456213848881bb030c06e4d1384f631da10dc21f0402086a688c94d0662250a687c445058e0f82686c4070461342e12685369a1310fc24c4d0787f61222682c42108521fb2681c0ff069a0e0a1eac2af07a922be45783311169340612a8c1499ff100c1c04cef840a33ba076c0ed01b5160e2c18c8299fb0f34234856299f70f9c1f14cf984be122a67bc4b90add33d625d84c299e705cc5bf4cf1819a11ac1b2c34b06c933be10088a099db10540e74ceb840a08aa268c4d10a551d9e0578300832306440bf45178ece145c49183931235145e28b815716a533a612d848899cf01541a44ce584660422671c0ef01b533866388c3d0ac9337e1a5835299bb06b411b4cdb86ea122c2b3c5710789145e48d838b0acd0cf628b833c99b3160466bc4b1090d3356210848680e301c404045678ace1d9a60bc34d182d334622184a28acf241c49985671251305e2ad8c17070216046684cd382b20e04668c3ff0925159e1a68421090e15bc63d8566999f313c2444357818a097c1ab8489199b146c2bc4ccb985a08aa664c3ef07c12d265a68b49061a29d2663c19302f533162bc84869987148c1c04cc184be122265fc073012532f61ba8c4299770664113436386c61474292429d83e20a7204dc073013515ce2118572997330f42444c439886156e29184b10ab502560398094996f0ba41e84cb386ea0f122b3c567070532260638c7f86a6146c2a04c71884e121a62bcc3d0915312661e8486987714542934c2b816e0552614c4b3078d30861a782e9070130760cd83f2983303144834c1385d60e02608c50d0a4926d600f80da8aff030c06d4573855e031a2b5c1a7046115a622384a28acf03fc35f432588220c92021cb8907b22fe2003c007008515961748c10850b0a14609455f88fe30aa03ac03b00e9156e23f8c708ab3119c63f45518836315a2a1c3a51841) (ReplayFast.packedGroup 6 0x22ca6d8c2db06452976163844514b9369e13e8da689c70f3421d817309c5318e63185649b5f367444f825512dd36b612d824712dd36ae0578c949b23364446882530e210f7e0b983de9a0b12ec6824da98746305a6d3c43f18a5369605082b09b4710c420d8cd8895312a42b74da184b6122a6cfc08503d914de69f85369b3b092412188d09b3710fc13e825b1a4b34946294d998852096466c4d97896a35826cac873034e303c4914d93876a129a6c8c25b04aa1a826becd7d047d08d611a84169b1f069c69f8c0e8abf231c2af88b299430d2c6504d8d98662c7a3d8c1f703ea1ec20a4c1490942052a264c0bb01ca13226c5c3b717ed28fe08a8a3e89db13b42814023804629726c4c1d106090f8622183e0956307d45584d87865e023229ac5190a6936161da84aa9b0707d46c1452186620e3c29085649b0710d42284d8184ee0a8203ac0a900e935fe1c78ca282c305840e64409879a10e4175840889d713ac2bd429d84ea0a72650c24908fe09b41028ca0899b08142664d7d835a09a222dc40508b608a2266c34b099935ee48f827510dd35de6bb8b409af3043c5224d7784662cda6bac3e908d2034a2afc3a11945135e1738408899b11ac2af43e5807e01041f2417582ea135c2664d7383ea0a8a6b8c73303e21d0a6b7c7e703e221aa6b6c1f51ac135ae14d8b40899313240444cfb84b61b4a644c33319110ad620e82b50ae5146e081816b84de069c0b5445f86a6146c22f44ff89fe05aa626c40702d5140621a84e70a3208b467d850087bb079462683dc9ad3139c28c81e5089e33ee0b88cfa87c7110c1f14415869a0bac1c341d1881a10540e84d67805e00ac0e54d6586520b942044d63883a10644d04d6184f60a8a6afc2750545049e04383a7024d357608a8b369ab724cc0fa881a9ab31e7c0fa87449aaf29c4568812516a535561298752965b0bac1c44a4b95562be40878a4a897b0d3425e4afd80c6323225ec2e9070d0ad625e844e85570aac15a42dd85ba0aca558c435089d1fde07f8aee8f772cb43dd87f6949f2ac457e810f149d0b164438275126d008e02082c500450b5e12882d68a17142c2a94b2d83ee07c44424b23965a0a6c59147bb83ea1eea6a9c019047d35466a8827504ee1d126a8c76904f6206a0dbc41f036d353e1fc8386976f15241ef4351976e2aac1a88ba69a9b09e43464d4b84fe0ea424c4cc389820d3c1d18cc30b0135262a5855280f301e40834219843207946a3c4e709e13506048808c92af10d44ab40e38032038a653c173194e318268ec9530dea040c4e84d0b886209440fb810a985b09240d38ca5185a303a682c249091215bc514827308ca303c2008cd88a5b15bc2008d1c8a1307d4296401d88760fa44ab40198032007408344af887e07d4284849884bb09740d081f3095e32d426f857a99b3333c62942ff85fe30b46854c6187d2320a2a2c3cd0a8924be1d9892e96bf106c66c44c788363502112c0e7044913161c784c6850b121414242d584861312075c2d501d5258620d8c6092af106c5af42b182320ac2076c96112ad02fe05f80ec8e7b0e7439e4cbd871a32f2346c4310d19065605881948ab310e42ac448d88363412053c0e5091901b6053806c9a8b090c0fa84c49a8709540fa853d0349336666c868c9a83333c34644c584de13145dc4d3f991615ec2454d1d945208a260dc103070912ee1fa83fb183507fe1da807e838324cc4be8281110506560ca81c103fd0c6e2b084ef0431020e059808281d30b6418d82ca806b00d407484ba9a33017c02c81fc998f0ecc1b740eb831603ac25d40818162020265fc0ab197d331602a8346816f02dc07d4c93884e0ba417b4c8985ce0bda630c1f7057a300e62d845096bf07d42274b159982080467b44cf85b20b22158cc03017a0ac20f4c43503d10cae20c832a812b02a404a408180de020216bc16916bd089611284cf0111016e02d8b1483a7045c0aa41cb8396103c0e942b198460222154c2a905ae0ac25b7c18116dd13ce1d88bf6899f13cc2674c31881a0cb2614c12901b9022e032809f0115309e06180de8ba717542e980609823002c0098060980f002400880608a8b15842a283de85bf0b7c1594c03823234aa0a0c141197d2fde22384aa9773090c137853686430ec42b4410b88ca09e410f810b18a50c7e18f8321082d006e16582cd00b2006c04b4baf80b2309a036c06d012d2d6e07a80ca96a303040644b4d81220ca2599cc1106a92cae21182af19112ca60818591871a0d3c1c1458f8b1e16440304197832e0732590c0b306910eae24889af07552c5602b815c961b14ac645822a95cf040c68e496187460e444ac495792ae0e5c4b04a9b83c62dba54ac1b1046d29761f28cc707c120c619c83351061290e21581d08ecf02dc3b347a9815232fa348c03d0076054a063c2af018d1a362328c528d1309542454687999e124a192c3250d1915661e685588d0b121c341cc3d182512e622383b703f50f0e15e8c5b0a010c96347841b064a1a1c34483c308060d3c24184870ade1a04341820108d612e21e1c68f08361a241928687069e1a2c1c68487187a0e02192c3250d220f0c1c583b10d161a14347873d866a106c2438c290af115460ab8b5687870c943488689078609ac2a886828e3314a420d8cc48aa31a3c0d486808787))) (q (q (ReplayFast.packedGroup 6 0x36e42b7861b02b2315430e8457055e0d5c2c94601841e36e430c459d841e17ac638856f02b235342f34287841e0a1c1458616850f083c20d828707b6093c107843116be164a2c7c20f1b7218021edc28707b5125619c8c00841f083c32143db834e1252107c62107b6181c12a821f0402083c2ce43db84f21194027804d00a2014c1ed82010bca366c2c7454f8a9e313c1834d2f8862113a635cc6f196d30a619a8c1798de354a5f7c34f09892b4e090811915a529ce539811d14c52b3e1248dbc94df2bb45378ace961b2c341c1439588360e524b5caa51af22bba1cac39512d5177e21084290bbd0936214824c8c6b0f2c2a584d9196916fe20d8c6a875f16fc1d483af0c6916fe2df83a50b892fae60b86cc861b119435640c78846031a118c23117de0c345f5423186220c3c5f4417588ca0814118414182ea0222072c0ab0281009e0728026935b011c0ae43ab935a0eaa068c0ef185101f6068807c9a5b03d464b47a982561ea20e2c1c503f1201e13c8806849b068c1fe424b849a097c1258980849b1c8412686d899ff017402f8226992b03e4113805719290e9e17583a68a7b14f46524b6587d20ad2103c20704122d9267dcd7d047130c60f881f70bf12fee2058c30952f2ffc54b830d17f532766c3844c9917111c177832c86930114025834887cb110c1f24c3b83ea33ec6c14a1b84be125a275c4eb072e0e8c4ff44eb93e20e444f5420f841e13ac6d041ed843a351c0f6431b8402087c18d41e58876079224ac43f09290c5e1758d5318760c5a118c3a3069e286c67f82310b02100424d4b2d869e2cb2623c467188d31366cf832c871309cc1d18463069e091c0818389143631321d3c3a70709123e247822e817302cc05c449788361222140c5290b0e14ac6458273092d07961408c6902e632740f24c478872311a684c1f51b2e15ea5a6c277035114b613b8d00897709d46a144a984e612ec254852d09110cfe19f8b4c93df26bc4f74d0383ee1c8a67dcd37054523e61c6839511f133861c683951375337e2158d8899a70e4c5a08ccd96ae12845a94cb39aee2bba657cb5709420e4c5a94573890a34ba2b6c56d0ae52ea65d483cf16c50256095809499270abc6388ccd19bd15b62b68c7085170a2c6dc4c8998f6334a62fc27902ed316e13e8d0885fb0bbc17e4b33972a2a1c0ed8b7692f7118c6d344978932125c2008d2c86a733542ba850d0aee143c1a682af19c2324c1e083528a3f147c1b3496388320abc4b18c7092f3118c6d44977886212624b5c335090e15c46124829905231c24b1cc5f1911256e0fa824904de31d46524777869a1dda4a8c3351b051dde1c78684838711940e1428598f628a414244bd897a30f4638443d85d610f2093c27b024d1b4e2bb851912ad134e2b284d307a90a4e4bc895112d60a4c3bb86d31b4215bc63d896312970e4c6814323888e0c8a4a0c3991965239e2588c709053316c6c1443d887a330a3ebc39708c6153a257c27d095d0a4e4bc896b0fae25ec149895b0da6096c4b18463072e31f421889768faf25e44bb896b0526256c20d88e7004a252c135849f105207d43eb85770ade139c28c8c7b1b060ce44a08caf010a07a420383d112c51f5e20d87d69297106c5fb894b10520cd46e648e792d60a4c4ad83b71296258c1a78cfb09890a4e149896a863f35fc062834d16650a4e149831f12f6372c473839b08ca124c4bb858709660e6c6e9c335078d0a4e1498962982f0e4460b497384021582149c94b076625cc4b588e7092209e41c88829052625dc0fa8ba11a762d0a4b9c31f12f5156e24c855b0b0106de0fa81a1036d0c7e18f89771ba610644b94dd3876a20a44b58bf712960cd44bc8dcd9b0615542588dcc995f0cbc19a8caf12950c7e18f896a9b9f087c6a147d799f6122218fc82912ee07d413583b51b96009424f8dcf128225e420d8dd31b9a15dc27385191b060cbc19a894b06520c8c04281e9033e06843eb842b063d374e20d82ef12960cd46e8c45119ae15526e7c977105207d46e5841d067211442aa84b112f2373666a89729b9725dc21a882889ab145418b4005899613540024081838a02026a9c34f0742304a683c24909ee12c46838c0e836306c46a94d638836358a003c435000d138e0d384e29b9314942958563191610141174a438356290a6e3c433066a1132013c0bb004d37160d3822899970924665848a9b8727441c889d69b8328741c88a0a8edf091c3b74dbf835605ea6dec24704861aa267fc4f70a4633fa6ddc33508a1343619c841d08a11f6e20e87da9a0b0cd44d24337866e0c4a67fcd0d0711135e21384d699d70ce417b48a78672229a66ccd0f144d286e645858909fa14a41a783a309360ffc1c4476f820633aa0e1c205050634120dcc1b90386105a22fc3cb055e117a263c76f1a1e1dda254c4bb19b10f6e1a683da87fb123c11443f7879a286a1edc3db07ee0ff42548486828710c42634073828601ca67bc3cb19ee33524f3c34d0696279a5dbc5750ade158c63d8cfe8a3f2edc28f4db988622d7a697c1a71b690f6e23f85610ac616042ba8d2e868b0f6c1a284c09b6f10c42604c63887e0ea46314db588820b9c2a543bb894a129c22383ba9b67104c0e74d2f9a5e121a624cc49194514de1268536933b26744e08333143922b645688cf0666) (ReplayFast.packedGroup 6 0x25c020803b05de0c9c222842d01a602341c580db02c619242e685fb03321914146853b0b02148c4a585a282c7058c2c28c810932172414685f682c70114020803f0092146405685c50b5617242e0834d19021604291838107f207f40fa8ab1175a0f645b840db8b8e191c2f8864f0c820a341a6853b0b02148c1c180ff0b3d034e2ea80ad808e011401d803d02aa32a465540a3855e2fb204bc3bf012e011c022815b075e2d4a04bc3bf0cae192c31f838f008200ec54b4053860a0c0c16d80ad068d014612a82590ce9013e0698513062501361a783a10d0900c60ee81db16f500be5408a7b03b22a2a016c41f034207cc0da400f86720ccc4a4400d8396073c0b1816e801731ec5148270801300340288183001e0f9c00486610cb60fa4145865e8013002401680db0c5618c42f5841b001606942bb85191b060cd4316402d81b6002c01685df005e17842eb85db034a15dc28c89510bb900be06d802f0bf217b42198961066a17ba017c00b005e10d406d896104ba18e419a864c805f00b4026805103fa002c0178659186209a416b400f8012002c00780310c6200b42f083d30cb100c60078009001600ac319802d0bc60f4c32d402d809a01440fe858f061500ae36981a4801f002406d85fd0bf217b42f584330786175c2c782650055002606d80090bda18ec21a863d084e002c0d281f50aee146422883390c6d002602785f9066610cc2fe842705ce013402980db05ea0d0c0c1800b001a00bc02880090716003c04b85770a2a1464189844d05720f9c0ea83e102fa17d41ec8b5c801f060c005802d005e00c4028805316d22aec1048bc90146003c23b8c8f07e5003e0c1803101b600340288bf105160034007803100a2014c0be82c90bea2e041ec8be8814700c42508bf28013060c004804f0bf20ccc21985fd084e002c0068051012e15dc28c844d07ce0a2a04bc4270145002602785f9066610cc2fe84270016013402980db05ea0d0c0048097005a0034007802f006201440be82c90bea08c40eb820b06222b045b681e11709082e02785f9066610cc2fe84270016013402980db05ea0d0c0048097005a00bc53b8a5f14f20786105848907b2151a0ebc5fd084e00b40178abd16d6082c24485770a3211340eac3cf0be5013e0ea804f06621942027c1d50016013402980db05ea0d0c0048097009e00b402881d703c2297c1048227150907860ea8661084e11fc026805301b60bd41a180870b960c540ee81e106ae36d42b78c7086af013402881fd146d0c563308427009a014c06d82f50686060c005804f05fe1894147815d1679075e330842708fe1104026805301b60bd41a181830012025c0178a3114ee021c2e58c710aee15bc26b857303c218941478b6683ab013402980db05ea0d0c0048097001a00bc028833303aa075c53b817b16ba07f40ed8b6083af075c026802d00a207f40fa8aa883af002c02680510412075c0fe81f5171d075e0eb804d00a207f40fa8bb50cb611dc1e78bb283af0134018805103fa07d45d241d5883a11fc2438333083a1104173804d00a6036c17a83430306002404b800d00a215dc2b785150a32114422683e703ae0c5451782b91b6a0f840ea817d14f1075e199841d001a01440eb81db1b6a05ec51940db81b6060e0c186650cd217fc00581a50aee14644ab81830cca17fc0fa804d00a207f40178031095a2ea432e40db81b6002c2fe83870b520d5c0d2857b096a14b42f340db81b607d41ab438786ae036c1c381f50bf90e1e1db8357088e002c20d84ab04d606a41c343578bf20d5c1358d8b04f6172a1abc6610bf2002c12a86590842329417f857b0c4a12d425c85cb0a5a1882078c1231595036e005804f009a01440fe80db0bfa198407882270c46087c13a8b8d051e351431440f181b617f42e7827b00120134049805103fa002c027802d005e056c54f8b1f14d630cc587812504122b2c0788b1a81b7002c12a80db034a15ec25a835705450e1e22383b703f6179c17f861686af002c06d81a50af612d412a804d00a207f4027802d005e09ac6c5815b153e2c3c10482a481b7002c12a85f906ae0b5406d862504f612e42e543578016087c31040db8a7a1962005c5e50016060c30a80db0c1a184425c860312b6182a06dc60d0bca184420d86050c120cd46c1855509620c1a005c1830c2a0d5c2d68009009a024c30685e503ea01440fe804f0016056c5358c33024a036c56543578bca16b413d804d0c1a07d402881fd009e056c58f430b84ca359a180c34f070d0a2e0bd83e2850f0d3c58641e5834e0792118c23115222a4c1858a8e8507109431a41d1883209f421f850918b2319a0c1c283009a00bc028818303fa083c5b14183830619840fa81d08507060c33081d103ea083c0c1866103a20134016802f006201440fe827d155a18441058209053e141c32d851908322ea4697420f892212b20e8c1830bf900ae215841b005600bc01881cb03a207bc180832f1ba1060e0c1820f050e17a42f382831b710a1e143818386ae163c2c98183051617620c1c20f0b2607cc0d08357083610c40158031051609f415e825912c2136c2bb832f0c3e060c6b4428b8516083a2c9c20f06ae163c21885e70bae119413c8d988b1f0134015802f00a210ac0d681fd03990d5e2ce827d0c02163c107841b060e)) (q (ReplayFast.packedGroup 6 0x28744f18a0b11b224cc13c82f2887310e450644ff84e609f4415447b8b0205da21cc439069a2724341848a887310e41c883a5137d10e650f838f1391093612683fd08420d0a033c3910f2500de237803700cd102620d8c5d092d0c762568b5683b332c40ec81dd14f90be6177832285e307d40f242e1890610220afc2531a45052621a8d68809f10e402740f1871a305a073cb1f01e229aa033c0670aa211d4073806709fd039e033837d1856163a033c06701ce02dc23c847b0a75039e033847916ad019e0af8d3916ae039c0af82e100ce2c8417c82f11a72172c2568d8b02920c741b8c14706e10526223814906d20cb2178c3b50959039e0af8d3901cd057e07b815f05e20244237837d02ba2d5a178c5d502be0ecc2378309022e0d6404680a786d2029a0afc5d508de172c178846f0baa057c13442f198020bc41df45d588de02dc5ab45cf8a8e0c3c2c942c988ca1a4a053ca5b158a2a6457482c9014d172e237858f025a16b22e3c3b301190e6e2e3839b0dda0e44372439b871e0e6c38445c78e261b9c1d287008423084c1088ad68b7b1fac0f988768b5b2f945e8829b1779135e26b8b308b5307d40fb87ac856f34e415b4513954a144c59b459d8832107c1a1459394c228ec0878a688b1f11bc5ab4125824a162a2c1c41b083a1b8a181c41b1806125a178cb0b158a043c52d42df86860fa43f941ed851207b20afc15f06060bc416f853a8ae7043c0888a52839b36fc0c681cc8ae307d416ac21f05a910de237843716ad15865798ad502362d1229dcc01177a112c60543f183ea07a2018c3f100c100be018802f0a762e7a2a3cabf14ae043c58344ff82ae13fa2a0cb4115a2048c53840e788ea13fa000c0e7000114f65e0829b172914ee0f18b708a6b07d45d8451382222bba000c215000106ee0e381ba88af106c11844418882115c51f8a9c82272cdc522811315dd144634986a30d021a5461686a88a132b445a0811b15dd00c6018802e89ff2c945aa844b169513d63b283e90ec5072667d8264837b06f40e48416881b103467644f1881636ca277caa51aba29121e1c28f02a10efe1df83c3066a1b6a181c42b0605136e613815089af2c9c14d8b4289ab07dc0fa87a489a7249419a8900898b087c13a8b8c895314d4228449b8836107c3ed448d915a0cd445342178426085c5ba448182362baa0edc1f51a05062e53781db14ce048c56341898312062c589408b811634ac52041d783ae2d1201fc03f00c111566c584ac82332bcc53a811915a904965358acb024a2c9a229c45507ea114a1eac1f703ea1eba199c831066620e203ec07d01150f4e1ea83d288ff02a40ae44578222044c51e444189ea2a820edca6f023e046c531400183b60002173c1a705cd10fe21f8ad314e510fe5338ac7024a2bc221bcbaf01f5109619a8c6e882b26c40fa8844880712140d384351a92360a0f6c173075a0aec0f643ff8aae371a1b1c34f06c6354a105c20b186d08762c18c6c83db021c220821d03da13c420384d4812f080c12180968713096c644856f09150a06140838887e7040c58643df88ca1184231890e87b3257c1c68968856f2964584810f15850aa61548db1056d0ebe10183ae87ab0f541c8839711790f5646383a3117d0f4e46988cd071a2312199c873066621221e1c33906621ba21dfc70f0dc20ccc373400f801e34444b6400f801e24fc19a8938850f040c1c68286875726bc1d543bd980e304408643ab875627bc50143af913a0804470422f89ee148c0818c1b0706101c117410b84a6042a1c0c39f12ed0d0e1a183810fe10e1e0ab8b4086870d0c3f443818fca19f41c087e8870b080c121822887030e0412d87ee87030e0425b87ee87030e4462f87ce86871fbc1a1825b0cf90d0e3f687ef091a0d0c3d987e303ea122c2bb857b0a3212d46c183350fba13cc13582a286af0f1c2b8848886871f943f7848d069e13143ee83570faa1ecc1a187ce86af1fb43f782d70f650d0e3f4838d0fda07e425c81f504ea055c6c6433f874230a219bc055044d086e13b820109060d3c066856109de086a193c43b07bd0c5e1c980ff18de0e1218ac34d05d20abc1ea84d3062a15041e0851105ed0c561578c7f07a9066e2b7819a83c301746734185884e32e465b4141886e10c443f400584f2303462f400388ae0782000c185000a130c019800100060502188c13919190c2e14784a6860b091c63442f388ca0bcc294839109020d341c083ff0806126c4b9858085e7161c0bbc39112ee12640bb843f10310b9e27f841485b7069c124843503ea106c6b48577092d0b5e1378249051905ae1248d3f02d50b26611808a851b106c0fa8c7509110a2e20d8ccf0fad09c612482731a490976258848a845f11741174231891230f46a94009801224ba105c00905e501860048060832705fc0c8819308f9078662b838283af29d40918ad483ab109c41441cf87420c5a0adc41902b5072e177833e833311fc58a418388fe33da0b7c483176d058e2178ca682b710bc284412788660cda06dc0ff024d034e6b58b24815b09b43b7405184b6014204bc4630951008e2568b58802b00ec0208097011a0ef406d8015015a16f402380450b9a056c19c8b4a802b036c04b80d30b8e18bc00486470026004400a85f102c6193c222802282c71184631864081b7) (ReplayFast.packedGroup 6 0x7ce0f9830285530a3414fc3311a090a361a08bfe84970d3c1c6816e8407092c417888710de2014442849702060d3c1c68003040605ba140c88710de061442041cf839e27aa12fc5a910bd08c61ea886a845702140f44219843e094c0fa827502e60a7c2768c9e83f7119c2358930836b06d443741e584d207e43dd8b9883bf05cc13a8201043e08620e7c7e1117a342c48541c3918a218c0768914836b25ec48f80ed119906660f881a10369061e12383a30501060e0d181a70f6d045652d8bdd022a2b120bac445058233220a1c2ab0551049e2228148812f09f4403408388c60e8c1a7838880d7091c28d404d810600cc03583b7088e01340fd86ce809b1c3c35c804d0e1a1a2c0fa8d9d03c90136223804c80d700cc37d86e70e020e84388870f08363124379404d8d161c4413782da806b155c55840338106025c25c85e90106025c25c8117028601344f98655140227646988199138228642198ca305d6119c15d85270a4a0d8c0e785150a9214741bb8313024e311c2ac83670892061c01a82e1098601ac0ef8032809b025c20d80830972364424485750ade13a463d822b02ea106c118815f121a013447d4175939e057c48b4143810612e4147807f071605d450089d91382328c29284e9028505d6041828f00fe0e2c25c841b1b22121c0e182310aea15bc2748c7b02be245c65188fa81db087c25d4097810636bc04b89f312de28744688a01069e080c081892508d603b40c183b717ee09ac0ba40979b5e122c2ba84e9012e227c471815f129d025e6d7848b0ade28a463d825f012e040c2ea8d4e846327344e78231135108ae45f855f1175060e0cc8182812f025c12f81030456123c42c84070601097e4328c69122d08ae0d38c69091e040c48b41c3917e231c02688b282eb070c44f88d102ea1ffa0e1c1c312de21d42b889248387106c50d856f1452070c4138dcf11c5070e17f8ae710c906662f589f282eb09bc146410b84da06a2041c1750216288404187eb085227d44698a03069e06640e18a1e83331014493846b0331070e51087eb085233042bb84dd04c216f465a8a148107042c46981c30856020c0d6810b13ea280c493846b069e288412f8a1f0836115c0cc8c3507ed070e08584371406267c4fa8a21069e287c20e84ad14723014674856f18f6234c610835b0332249a0c1c9f314022cb44e0414391a224940af89d8821736440c1810b13e6243413c8142821736442e5810a8307287427589ff05e6248a085c5e503060e8c63e8a1d124a23440858874830717942f389fe809f0aec02740ed890a372204bc203040a2242041c0ed0106288450f841b12e2093c1358927040a1764115408381da09ac041896d12b225bc21884630306314a041c0ed04d6020c0e189f1012e233a0e1c24f01da09ac2ed85e2830716042588a1b113d03b66d684ad04ca2f541cf80ed11d62882076c0ed13ea25c44ed8927142a0d2c2358205030503b6076895903862432076c4310b96106c34383a301da070c48b44579442115c4e145eb94020e844e045e993e226fc4ff8a1d1aa6096c2948579194a28422f3c865118e245c085c1f5021517962188d168bc731543468463121908ae244856f02b228a4115897112da1a3447144db89b6053a050ca8917862b8c5cb8b790003028400045e197c62eec14d8bce8bbf2bfc559810f14a114f629e8bd28bbb2934557810f15f5176e20d8cce8bb3280c0818970823b2bac08e8acc824329b40908aea84132cbc55282091621017602e8cc48baf2c8c59f407d95e629d408f8b4480cb019403e41758e221c4c37d870112f21bca059c41b0331020e50089f312de2494081817480e302cc041807105f5092e12588a5049e23721efc3df092512660a084988bab0d3c4f389cc8b97118c232890c868b10c41a24567969e2d4c1e08b4a8a87018c65d40ed81da25c229ccb4114e2078c58b447b95722c140878a5481a7034c597439f92da09cc50f431f999a0c6e577812114e1019e1cf8066811b00ec020808c815b214c4ee8c2d120d029e18f80ad014e00dc4eb89ff09060d3418d8797048221cc13d81570e1e35dc3fb431b876a0a3c439807f1246285c13a846902e60f3418d88ce863f02b401b896d04822874245856f14523652056c0ad014e00dc1208373063e278c4e8853908f61e2a29cc9d1076a12e414788531356241c1c7827517c511ee29c825d0a610c7e23780ad014e00dc1b9832108f614ec18f8a0b1192159c344431f9886271c46c831f0e3914ee29d8393073a26e229dc793071e1e0a23dc28f1b250b9e6bf8792815b00dc05689e30383254c4298d1d02d502b60538037015a11bc19040ad84820704245856f18f628a41738d7f0dd2253405688fe85cf25944358c691235070638e897d1106282c4e381c102060b9a21cc4b119f1109e213833106ad0f260ac8542814f12b4053422f843e0012054c22f04e611ea053c241006e029c05489e31b86274448382f3896e317a054c037014e02a43878a1d124611946cd887281530dcc1208037014e14ec17940a781ee00dc50f871f06e628b44f28da10af212cc1e2838b07920cbc2b78c7b04820d6450684390b962d5c4a58d7f01f634e405480a71a81172e50f8a0d0f420e4c621453b891615bc0ac853b0b1f246c636886a8a770e4462142f3945a)))) (q (q (q (ReplayFast.packedGroup 6 0x25659b8083800a1284003812f0392020c12b825b0112349c3e24083800a1284019812f039204cc238800707162f045e98ae10426223444a8cdb1115015e2ee80cf0536177a007c89304ea2002006c96701ea11fc0a94007800a003c00380bd001a008c147808280a7094c59b4023800a01346c584ab08161044238805309b60544079806300ba175c26b83c10af9007e02b8336801b001405e8007003e09ac147812d0262099464a8b5b001a03ec1298bdb15c22ad45e08bd9018a087c1ae8902801b09945ad805b1a76094c05780cf001a008a00fc005192a016c05e8d3b009a362c03f817f003e025402cc02f02da178200fc005000e02f4255801f0822102c6c5815300a701b4029401f8822102c07780df02ba007c02c82b30ecd008e12987f519f215bc2bd8a29096a34040118ae711d207dc3e340cf954e29240878af6801b10ac00640bd800a003c25080bd025e07241298c9516b62f4c5e08ab516020a6c1038573032a2e5205ec005001e12841298083166e09a467d8b5108e2029606981bf0411020e1298265166d003e0028253001e129c147804d004a020c64a826516b62f1455b821f1831020e002800f094e0a3c12982651675003e5ab8c95027234ec2d64007809a020c00380bd0716003c4ca89f9058226cc20e843305e607d4430400f809a020c00380bd0682003c14f8b4b025e029410f8bcb1b5603e40658546817b0d0405e89ed058226cc1c78bfe817b3384154800f9376271c1ad898a800f0134041834104a633e42b7857918f628a4259800704ca2f5c59b800f05822ee4047838b025e04dc09983c5019e2c045438ae106f20cd419d810b0561023e0b68bda800f013467c857b096a15e4259808304a602f416083c7000e023a05ec005051e013467c857b096a15e4259856f18f6020c1a08253017a0e2c1e380cf066a0ce44c288ed069e0804235816e819f06142138d53133102f625380a9017a34ec2f088f9000f001c0b640bd96a62cbc10f88f8815311e464a8566814b23cc48e83311201023e1d188f7071e242a041c0051b160a3c132808304a62cdc69d8b951ab6087c64a8bc0810700146c5828f04ca09ac184825319f215ec25a8d0105460a841118b37025a04d40988b01150e36945704023875e23846e28810800b001401188dd04b6236c24b857b096a225c402806983ea357a011c005004627f40e189fa804701340028023071a283c67c857b096a023c5074023809a00141298023050212b46048b57026e04e469d8a9917ca07745de4023809a00140418cf90af612d42b78c7b00d2094c011808f0b2203f4256838903c9023e6bd8d01123d008e134842b00d206b40268005010633e42b7815918f6094c0118c35014a03f42c8808e814b15ec25a856f02b207ec047834f02de080411f881d126a09ac6b9408f836a2832011c4ad19f215e425983c70ade31ec1dc80231a762efc0478d5313922134225802a811f26f419a8a0c810700140418253095a2cec5ef8139058a2f52041c005009a283c034825304d2221c04189a7196e14ac25a8937058a3052041c1ad141e10ac04189cb186a28b45158467043224da041c0f1066a28b2034c04d000a01a41c683d9141e33e416d856e80d30134002826504a601a467c856f1452099412984ad04062cec5dc8d3b12fe07d45cc4069941e260408184ad16762f7c0978b02800f09d46804005809a01a41e98007000a023c12d8083115634542b7815918be223a047c8b1119632dc294858718be2252003c06907a6230c45e825b096e023a002c04d00d2001412d808305162322002c463009a01a41e980a90c26183c465834f191214bc1e283c705a20de421e88b7000a095c3e2842b035a30d446c880306c605041ef88d7068a22546618585043a05cc1f5810105da139c0034005919610f4231834f1912140c17a88950c1e184c13c800504420a8c052833d095e200a054c089017a22f4054889a817b033c04180bd1139033e4518187119502f6231827304e231141fa858109620d82047cc5f11190226123825b114501a6044804d00d20e441cb81ce8113013417f8069072e0e444c784ad09d62d5c0f0849480d30134129822f022e12b46048b57077204e409b8133190a0c245f28a9915d22c2c13e8069017a023c26184cb019e02241cf830186f20f1217fc301035a013421582ff07220e5c1d589ed186a215c4f484eb04fa16fa17fc04d04a608bc2158301035a0e8417f8c35079233e42b781590932320413e885c8793218425789f885ff0bfc48843a184a608bc2158301035a118c1d08c350282124c2c084b119f224cc257881a87430134129822f073e0f1c1d080830516246a1d1c8ef11ee109c48943a189a624ca1cfc5310a5e12c40ac8cf90fae24ca1c4cd2707122cea180c25304ca01342568b3b1a762e641cf830103ea215c411839101510e7e59d839717be04e45ea827d04e613fc145882c871304e45ef41df88d2077a1bbc0451359077e21d81de86630cc40784367869e0fca1b1c27d04f21fe21adc38d067231aa17fc90b05fe23da189c33905e50c06460895d13d613ac12980a885ff0cd41e385310a5e148c1e441e183c2325a179c4a9078d0b8662583f907fd0b6e5148bb910dd0b061608983067226c2160c3351a4103a65c380e9170506164c481851371) (ReplayFast.packedGroup 6 0x13842a5855d03d20ba46c1808511e60cbc57a41538856105a0a7c001029d045612d8c75097d00d623481f51906045462583fb0069053e25c814f0dad0546630850b02b505260a48292829f12e434a832501da1ab20a6c38d12c9036613080d8800f2b3c003414b907e0ce444140078296001c36b414b800e095412486948283107421a81f5062504fe2c2813b8a32360c192413983f22ef209ac7610f2e1e643a080ed0e9d04be0fe8bbc820b1b7c36281050cdd00e601c8d2a825b0004192412b80021c7a094c0c30252338a08ac43b02e60f7206dc20507260414142856b0ade13f4243852907f2321a02ec05d01b5044e01482e305b20f82085c84f13b222ec4eb810b0f12095468481a4821f275c427895b13a9043612484968217000437940fb8216265c07d883482171b74000877b04fe264436e89930702160425884bf132903ee4c8899501f622a44c9843503ea09540d283030af60b0425a84b91ac21dea07dc0fb13290406258849681f724ec1248835034e23bc6078a290a0601a44c940f98ade28a4634883481ef0e341a7836506ea13241aa40f584f21c92079c4330a9503c612c82bd03ee31d2077c183040a0932044c3cb0111037e484895504da120c4c6890910aa25544f082e9083a07d427140db86d6133c4da836c81b310d40f940d58862156a068c3d51add033e405880f14ba205a05ec6c50aca1b2205dc86d03ea282a027c467009d02de07f83a6815f096c68484be815303fc053400b8492002a041c45d0105029e1d384d101b5002e005819a814303fc38c83a6813f317c35f409798a6319c23286bc812b096c6aa4065813e0192040c4350101023e1cc8cf0811311ac10d408388ce147a040c26f187d01be3ec8d3280db00040ab403783b635c2006cb3509022b32002c037086d00060008c95010100060008d3b01010006002808301020004132800d025204c467d4001810200140418057000201b4037836d025204c411c406f9a720452036c007010200040368bc500de2e62041c001010204e42d6408180022d5a037c12d00dd01b60008b5b00d901be14d8bd480db2b14585811117b901860ec8ba316e6078c541405982ca0582029c21704222b7a018c86903ea281a000c001095900be1be837b00c1008e1f78030801f09cc04b400784a60222000c005000e12e413284f300020ed402b80230a25001e00283b50002001c0078023827a008a007c001000e00141da805700a607fc255800f01b2035c09d802f00ae016420980fd01a608dc053808100d900be2a18191044e00bc69e80a90ffd015e06580c901ee0352029c001000a0ed400380fd00ae035c09e813b0956014c053806d010211c4069406d84d2104c2058a7100da01bc0f580d280df2d4c56485671696267418789b7135212f44c3406d8a86065c11340538002014a02cc265021a01bc2774057800a0ed4011c46f06d9003e1da815100da13bc006c0a706d9001e00283b5000e259c289896b04ca01b4147814e800f00141da814d02960a3c036826502250006002800709e604c464a8001058e343c23a8cc680030014279812d00b634ec5ad84b904ca04c409a8447076a045c0bf800d016e34e41948a4b0b26293c20687f500a22ddc0008ae0801b00142798131076a0db2003c00d026204d40968007000a0ed45ad8d3b06da02dc69c82b71496173c45a81f50ff5003600283b516b632540038d3b001a04a4077800e801b00141da84ab06da34e405384f10a7a096c64c4007800e0a3c09a8131192a045c132825316b634ec5708ab5172a2a1c5e08207000206345bb4007800a0ed42558413192a34ec0068007014e0db4094823e801f11ec527829b1495003669d8265000f094c29e4005800a00345ab4005809a00340038005004609941478059004a003c02b8be680b3008c1328005051e04bc0e44023809a001c0068005004600941858089001e2304449805711922284102836680470134003800d000a0edc09781391a3e022405d8bd5160609b4081888e801b008c006825b010600cc00380050112230c465828f071a225463c88028047016c006825b0482020c0198007000a0224461828f152a232c03f889502f6200c1c68b7d11ad00360198007000a008c132828f001a020c2558d8b085a02f404a80a10519008e006808300662f6c59b81e1086e023a006c0050066020c006826500b20a3c01140a180ae05b40fa83028047020c011405980b60994147807f097234ec038812b192a05fc02c4071851e33ea006cb37001a020c0198007000a04b403f805b01a204ac08b8d8b1a7632540bf80a100ae05b40fa8b91153629fa006c00d166d015e464838d11810036002800d192a127c0988135010634ec02d811700ae2bd46968b0117822a1c5708ab5172a00042b98b7705f636fc03840578066020c02b80af1a72057402e8bdb011f2f641e08bd680af2d6c0038033017a003409a826b010634ec02d80cf00ae10ac0e68b33011d015e06f84d518ee2002006c083000a34ec6c5800d01de325402b40ef815e01b40ae80ef02a5037e3e187bf0f7a0cfc3e040bb9142226c44c833f1139025624688ae8107001c0198005076e02f412d84710942045c0418095039204fc1348b51165e2d040698ad1154a11b410981bf0176062411240bd9186232c46c833f116d)) (q (ReplayFast.packedGroup 6 0x1240258347002600f401d86670ca6189c33185cd049e0ef432480330722040c00183f518f900ee02c8001008100ce022804b068e00ec197801100b21a441c583b306ae00ca020c04500960d1c009803d0022016402380490ba2174c2dd841b049e0f6c2d5403d80220164004808d0762173409a85d10b7617142e1841b165230f41b04013869201140258347065e004402c80130972111c2e685d10b56153406c85a6802712b402c80110002004a01dc377008a012c1a3834916ae010401d84ad0942322a009c5cd00ae16aa008c011022e32a40238045022e055401d803d052e062a008c0770022004c08b8107007600f402d806b0315016e02d8077808e01140e9405b822e00ec01e805a806700cc09a406f834a0804125405980b21692035c4a10231016602c85a3064a12b402b405b995210fa02cc5a307ca168402c832503ea016c2cb824905e2165202dc0450092011c0ae81fd007600f402d828f0942049202dc047008a05742cf83e50b42010401d803d0096039c2c58d8b07860ed42cc83470b360cd415d8baa80b3163402bc045009207d4097404d886636ea01fc38f182500c62348326805f11cc687402d83e219fa011c1f50649002625c8009005e13cc1358031004600b44744023806200bc279826b088e002425c804d007e070402b882b0492008c43983531079015e25c8009005e0edc2238031009a00fc66a8575069a01dc616896d06a6250c0e58027052633bc67e404d92ca00d4435403f806212e4004887b12ea00d61248d8e806312e41db8447005e01dc2798009110625f449981a7040a289450e89e314160d34135803105ca0bbc15589a5055e108c01a831517ea0dcc1e0816717da031c5a3831902620dba01ac45f165611a41f38cd88063220c0188a27004e0b1c048832c806310ec23481730a8a33f415c84e5189900be00484b9005e220c4be893313f2278c5128485040a11ac1a583cb0ac613e45dc88d8805f0edc00484b9005e23a44ae895312da25d4235814d06ea335464985750af2250c28e84b305de310461282b9065e0c8a017c009015a00bc42f8911185a27da017cd8b001209ac650802d903214dc4494023840a21ec21083fd005e03ba004c447076e053c004802d03ea008a017c19f007100b61db8447095609ac004802d022a0c92016c4470012053c124841b03ee00b4428880d0f56043c6528d070aee15d42b785550a1e13a45148c0f033e1004203803910660ce417b844d079e08343fe402d876e111c255826b0012053c124841b021a15dc2b78519145200bc409802d181e100401a84cd10b100be004814f021a15bc5148c7b0aea147428681f7076e111c255826b049200bc01888150f4e00fc4048353102100fe1eb84470612045c17780590072033c0cf881104520e14594845901ed00c6086856f145215dc28c824908360edc2238c0f1942067c2008407006a097c01c8030806b343c01382c707ce024464e40318aee143c20d803e805f00240a7810d0ade28a42bb85190a7e15d40fb84470492106c242802f040a303c0cf8035007200c201fc0f910b60abc6754031807e21e441d8353006100fe67e834d10ce20dc1f4856c80730bbc0a9403583ee1ed467e834d046100be40a87a7102e0cac21783e9055a0abc2268809065e10ac17e402d890a043c4098871021a08142ba8cfd069a2192011c249083609bc24481a7086a12142bb856f09ce146451481e91b06116c042832f1ac900261db8447095609ac004814f097201340118247005a206c4308205050e21b2016c24704d607d4151850509ee0c14035891c80471a3c36081f505aa1442004c4f304d60edc223814f011a008c17781cb004e00e415c82c3007e00b42158417035e002400282dd193600bc121880311ae22540a888d4805f10ac20b819f045213ec2a4802f1ab607d4440887d085e35d2017cb95037206f466f402d876e111c25180230396009c01f81810296288c04684f304d6053c24284b903f21fd42ce80350346091402b826700b60db423c802f033a2e2c0b3891d10360584016405b972e11d423b8b9317160f0461d881a80af13cc25c813104c62c7201ac7b90fe61f4c16f8034807f111c01182ef09e612e402b80590fea00fc098826300de2c7201fc44700460bbc02c87f5076e072c046803f005e0db202cc42b0356105a01fc44700460bbc01f805783f206e40dd81bd148500fe02d8b2480730edc01184f306e2322a013ca5d18ca0b1c0ba8179007e035c6564023876e023422384a309e609ac1ac814f09720c2408b8143004e015c52e8c651a1e11d41b78147027a035c5fd85c70046044c05c809d00b21fd457c8ba7175a2a0416782a70071015e0a18d631446037c0a580570176028c440883f10fa10bc5b240bb865e0ce405d899a8147069c21a840308a20b942a9832d09c208aa013c3b7088e050c279826b029e12e416382bf01be015c01380290296028c05d81a7141224740b18a048297249443a8a1902a2284a05dca231ac6028c0d3816511e626840b189a28147052c41f80a310f9015e05d81f510ea22040a5883f10fa0ba41f480c6804f12e41db8447058e037c0a1814f022e015c1ac8351155600141b48b9515ba091c121802681bf037c4e9408d807601040468c8b0691059619c82e90805058621a84d909be) (ReplayFast.packedGroup 6 0x1cca018c1350e561ccc04280990e6e02f424485770a3215243bb87290762027401887311a1e0f9c558872280631ccc2178723006e360c0188d0d065e0ae417c87268133021404c809d08ca368c39940d598e614b2068c001006902f63e080bd0af612d404e821f010a360439780010cf502f604284970fcd011e1c98046810b095412d8022803b10840fa801d024e0a4a033c01706362d4a01cc41b08321c5201ac03500720c9438e81f50d820b540114035806a00e416b8324806b1afc01c8035064900e601986d501aa034436c800900761b5c36886cd072633542b78c7b00720bbc05e40398d9a1b5c3688cd50ade31ec06a80d10db215dc2738579096600e41d8806707a2101c004803b088e0c9428c841b03ea09ec00e81488073035406886d9001200ec36683930dae042422384ab04d6055c1e380f115e20cbc19c8679020a0ca401c8085064a067c1f840d58d8e1b5c36a841b066a0c1c09d857681a31b5c364830d17d5016e02d838b0955016e01d813500b6033e3c2875b0f02096c245857509d2057c3a6405b80b636842b7857918f612cc1e3833505ce1e2a02dc79f0f1a016c3ca40cd8f6216a43fa80d119721642065c8df128a032c4a38465128624fc1bf893c80f705cc21d807a819724f44a18945127e106c3628ce90af212cc049893900121db408481570fed02d605a8bcc819309945ee40bb802e02ec4b540c78726287a05dc117017e32aa05cc11d167102ce00b8caa813b1f443d3809d0f9602ec3e380b901661c9205dc2d70fa502e613d87d303ea045433b40b38fa6106c3e684ad051e19dc67485790966024c22a87c8813b1f4404e87a6815b1b6c02486e8814f111c01c40a39a6e0a7204dc1d70136158204ec1f91085026613f80f4812f1b7c0248704802324a4005c9211256246404b892d013223f4008841b0726002c47288151a2605041a1806f11e1026620d8433066a24641c7881503ea0bca04bc6bb1242025c0ac809904fa205204cc1771231025e2b784bf12550256129825b11a1024e1c78dd2812301b401d40518002008a017cc3900a5008e35486a700661a7c01186ab07220b242a740238d3600cc011869d0d4e1aa41ca83070d3215e400484b3128200ea011c03300461a6434f838f0d4e1aa420d8c490d35008e004803b0d3e008c34b86a7064a00cc1c9814080471a7c279826b0d52002401d80230d2a00cc19280db0d25008e1d88009005e1a94354806f00a209a401181f9064a1a4c071817316dd023637180490e3900b60fc8bbd00470c94011802c802300240084045808a2cd2009c009002501b60008094805f0b1c017836a80a7150402985390e750156094823880a7014c02a4017802e00040c7405596f6014c5728215178d005e036808d00aa005c064408d819601b200bc0170002024a036c06d12d5022e09b8098810701dc09a8033010603fc500808d13fd020e0458a1d1402020c03b81350066055c0fa827b01221fdc5a08b250942018c072857f1aad0246500808300ee04d40198321014e2702045c08b011b020c03b8135015e00ca045c08300ee04d4019815704b609ec0b58cb312d9020e439887500ee04d44098b4d0ffd01de00080338e221a8435c80330e1d01ae5a081450acd0126024807700d61c8437c89630e2d01ee0f680cd075a0aec041404980d6012417a807b0dee0d04388808b06e61484383408b8e22015c5fe83750dfe0ed42b383251a7614d203dc06b00920bd41a0807b0de6015c01e838f06b62ffc1da86ee80f7258c638856f18f61c2c6bf870280d701ac37540778092107409f804080d701240ea832480af055c5a5404985ea0efa013c1a50ade12c40ac80268083009c6a680490d5a01043604049864a353403580490cee10c413e81f5012e015c35884451a1e153435d83e70d5e0ad4359405798b635341d286b6804f353421884910aaa009c035832504fa07d462d809708a60f9c02b4027804e10c401d8d4b00ed009e6a6843100ee130435a80271b4e0c92013cd4d065e118435e80270d620cd435c402787660b1c6a0802680ef353435b40498366083c024406b8d6a36dc35b40678dfa1b2c37f824900d6019c35a406f888e1532035c41b0335019e5148c690649016602680590aa5016e2128d7e80b3120c17580f280af343c1cd404b8096019c4ff404b87220ea409a404786720f1c4738530801f20ac412882d104e011c417839110420354023800f105d01260fb8138808f011c40f804909e600241484049904e2094411882d197a2082023c827104a0e3c4108d7f18f614bc6e9882a808b2bb40888aa280830924080403d93a6241445c803d0de210e4282403d8de222e4000821f04a636043c3403b8ce619ac338866d006703b419240038006082a00ac46b00dd004e3b480118e7607d421a81350b6216cc223830905ae1d5c00a87590022004c2a6838b076207e4392875d0ebe09640d082bd069e102418185770ade15e42bd83e7067613742738c7b096612d41f181b7070605c403d80fd03ce022c26183c501d60a9200ac1f5086a0ce4181825b0cd9004e3b2842f03ea0b5c3ab854d0e4a096427a840880231cec22384ab04d60a442a68c770e49000e02c800100b200442e685c10b8a0d3400183e50b9216d41e684690ba202cc2d74003802a004402c8047008a))) (q (q (ReplayFast.packedGroup 6 0x441928875002221b442582eb0922008419a8317000201a2001c011025a0054037801f004200140088157000601fc192800b005e04d4432887501422122017c16d16a5002e041805d0acd000e00a8157036201bc67d800b093a000c02d84710186034c65f8540802b007c120801109220084017803109560e2c01b813500d2012c02d841b00260d5c19c874b01f600543be4037804200240008d8500ee025c04680ad0b0601245f780fa80630044010844706820ccc192800100ad00be0108117005e111c1a0833300ad00be08b8157168209dc01084a5095600bc018850908e202fc0524031822e00c42a0807308e203040524031818611c403c81bb01a500be448888f112a011c444401f99ba007a012c73d006e202a00fc1f9004a007c08b8029005e2e4458e80550f522b6c0918a7e805f00440174025803e004469381f9022e00a4012802f810a1ee41288802805300843fa81f70061009611d8413081e045c57b8b91163a046c08f805500ea299200fc011064a00040368c1e803304b4008c01100c607e40128d3b0032007c01481350066020c67d809501c2128424f843f0172071c6944029802207e400c80251a7606b40108cfb0942127c014802f0479007e0388019802207bc00c800900ee00fc01083b5086e07ac69d806b003e09d401e403f8022006400481eb00ee0a3c69d81f9004206b411b802f800a159a00cc011004a34ec0318cbf0032128424f857f005200bc6ab8134805334640fc81eb0a9a00a2017c46f0acd006600880251a7632fc0fc803f00c6071c00c807f0afe150c6178052803332fc24e823500f2006423880c3005d00fe0088cdd03f1004601081f50022045c0214011802200fc021c157164900fe03b80090042007e0288001083606942bb8519009a03b43584011892201a41478009004201dc01f800519ba0084008833509a61f7c45b82750342087c12881df053a271428384430a0100460108435002224043ef88b718a2087c12880a280230084008801f19fe0d1c5cd8a3704ea2474027809c802310d4021848305d6016444a809d04a20684141801080b309d451a8b8d043e1f14027c1a100b1010e48e84c5119500fe03b828f001200f413a8b9d00021bac383838f17420ed437f83750ded00f600086c0804b00fc668856900160a3c0108025007a04d4492808300f500f609a803d006500fe01088430016018c1888b56807b02bc010c021009e045c28b804f022e00f401f82770179008601f802113ca241c021825d0b0231b4429404f809e00fc3c5404f800200fc37a403d807e00f2025c4f300b500fe01080850096017c0008021009e122c2b78c7b00121c141a6803f0dd1017e025805f0f26017c010804f069a122c2b78c7b007e033c2bd84b5197a1e3c279826b0542145c10f87508097017c010804f091615bc0ac804b00c2013c025812b0002027a025c04b02560e442c740618e86316c3d0405f8042045c0428c1f009e01841c9838b022e055c02f80670e09017e027811700ca01841c9805f13d614ec67284f280cb018408b804a80c3045c04c8061022e055c6664061822e0e1c08b8d1a80bf013c1ba8399022e0f14299851d011e145a027c033009e000409a404f8066045c0ab88cf018a2a945a889670165010e04280218e3a000404c80210e3a010c505888300021e7c0ab80a9138e0ec45a940439416010c4e3838f1439010e0218dc11459010e50580090f3e0e4c50e4021926600843cf80010e3900864fc8a0b144a022446c401b89220214034400b8016031c2528447085a323c0108bbd1a32018c0fc81eb059603945e680b5003602c402181b3009e045c5238a7516920004032404f809e026c06e807c809f04d43c880cf066a0214181404390be2d14021827b0f1d008600580c7094a111c20a800b018e129422384a70042217c021878f04f6021c5a2808b1519010e00086fc8043002c06381f510c2216420d885719ae024a00dc0ab1799002e07280df01b2129422384a7191e064c00582bb003605cc5c48b7f06be0a2456c80cf02662c6200dc0df00160aec252844712020ae40728c8f0326008406d80d9085a23d40fa8375008634d2005c0e5191e064c01080df01b6036406384a5088e129c005801b17062fe40b9837511e9006e06c80c7094a111c00d400b87160cd402783e9001605cc074402181ca323c0c980df01b6036406384a5088e006c07182bb17f22e0c1ba8173120d006e647801b059a0b2c010805f1a3205f403040e5818e10da071c8ff04ea33ca06fc0c7086e038c06d80d9094e0e2c64780df177a346460e40e381b60364253838b191e11f406f85431779037e0fa8a2713be037c1ba8be081bf0a6466d40db818e01dc1dd404f866a013c170855881b3031c09683ba80f727cc4e0807b1431035e12e80938a62024a063c4a7076a1542025c04b141a031c3d0406980d21e8a040c0310e6901a66ac80690a32139c3cf8745086a1e6c20c815b089e11443ce83e707c605c40408779026a343419a877f019e01bc39a8d51045901a601d85070e8a1e7c3b4806d00d1016620f8058819f033c01d40d589220266256855080630264018867f010a125c2bd84b5010a35b419240bd82ae334c085409982ae09a46484037810a035424540318e5602f4018872d197a04d2018c0310836) (ReplayFast.packedGroup 4 0x44006896708820114575811f031e29b2008c009000e034459c84a10529003e0038bdc801700d40688005023a04844b3818f088100260688156800b008406a800900061d54002876b01da1d1a004c005010a002425680c880130024007800500121d240d2857709ba106c042800b010206640b48774801700240028749034a15dc28c8435026a07d468680cb083601340678d83067600ac16983e70af212cc2b78c7b09ce16dc2dc80a7033e1dd40ad83ed003a0a4c263826b00fe0f8c3b8838b02e21dcc0f385911a560c0467a40098012008400282d70e750026002808504da08146658d8f0076040c39f400580421da4034875308ca09e462a821f0b1212d404882a08007004409680110006002457e826b064a00140058015038a02ec00940038012000c0fc4009803200240088157000a006c1358325002e0c7c009c01109220084034801303521ce200dccfb0013002400ac01104660a3c005c157183e006c042886d195e21d2004c0fd0012008400f82410006126c00c8157000a13cc0668b2480130014223854d000a00240fc815700522c92002c011064a0084002800b002a01dc09a871900220c9405b8848802b0044432400b8042106c008800b108e021419a8357073a000439f400b8042021406b80110002033c01287fa800b)) (q (ReplayFast.packedGroup 2 0xc94390804103ea161428c800b0856003438d8c350dd600e40268032801b00d40018721064a074438a400b806a000c39080410b0a146419281f5086a160c3718451067200ca004c0270045001e0038034800b00140ab80030639001e00184ac800b034408482650012001c005800f0012001c01a80d1000a) (ReplayFast.packedGroup 1 0x600040024003804200d40018325000e002436180ed004500260048007806a000c003802d035a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16163 : (runProg 6 (evenMask 217) (s16163,get4 s16163 0) p16163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h64 h78 h87 h91 h96 h109 h112 h120 h122 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s16163 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5204 u87 87) u90 90) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u57 Z1239 57),(R (R (R Z5821 u109 109) u112 112) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u53 Z2729 53),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R (R Z4254 u90 90) u91 91)⟩,⟨⟨(R Z275 u78 78),(R (R Z5305 u87 87) u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1564,(R (R Z6978 u46 46) u110 110),Z1564,Z1564⟩,(R u57 (R u53 Z3116 53) 57),(R (R (R Z4768 u78 78) u87 87) u90 90)⟩,⟨⟨Z606,(R (R Z5462 u91 91) u126 126),Z606,Z606⟩,⟨Z1973,(R (R Z7358 u46 46) u110 110),Z1973,Z1973⟩,Z3613,(R (R (R Z4876 u78 78) u109 109) u112 112)⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z5586 u126 126),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z2316 u46 46),Z7606,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3882,(R Z5002 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5225 u87 87) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u32 Z1399 32),(R (R Z5852 u112 112) u126 126),(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R u53 Z2758 53),(R (R Z4354 u91 91) u120 120)⟩,⟨⟨(R u4 Z340 4),(R (R Z5336 u90 90) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z7072 u16 16),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,Z3247,(R (R (R Z4792 u78 78) u90 90) u112 112)⟩,⟨⟨Z720,(R (R (R Z5488 u91 91) u112 112) u114 114),Z720,Z720⟩,⟨Z2022,(R Z7428 u16 16),Z2022,Z2022⟩,Z3733,(R (R Z4903 u78 78) u126 126)⟩,⟨⟨(R u53 Z1027 53),(R (R Z5696 u114 114) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2412,Z7657,Z2412,Z2412⟩,(R Z4032 u78 78),(R Z5053 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5257 u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1500,Z6767,Z1500,Z1500⟩,(R u53 Z2822 53),(R (R Z4564 u106 106) u112 112)⟩,⟨⟨(R u65 Z418 65),(R (R Z5386 u90 90) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1797,Z7160,Z1797,Z1797⟩,Z3384,(R (R (R Z4811 u78 78) u91 91) u126 126)⟩,⟨⟨Z745,Z5527,Z745,Z745⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R (R Z7457 u16 16) u46 46) u110 110),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3782,(R (R Z4930 u87 87) u112 112)⟩,⟨⟨Z1114,(R (R Z5736 u112 112) u126 126),Z1114,Z1114⟩,⟨Z2459,(R (R Z7693 u46 46) u110 110),Z2459,Z2459⟩,(R Z4084 u106 106),(R (R Z5080 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5283 u87 87) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1520,(R (R Z6897 u46 46) u110 110),Z1520,Z1520⟩,(R u57 Z3010 57),(R (R Z4714 u120 120) u126 126)⟩,⟨⟨(R Z544 u91 91),(R (R Z5423 u91 91) u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u68 Z1862 68),(R (R Z7253 u46 46) u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z3536,(R (R Z4842 u78 78) u112 112)⟩,⟨⟨(R u65 Z840 65),(R (R Z5559 u109 109) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2207,Z7506,Z2207,Z2207⟩,Z3835,(R (R Z4959 u91 91) u112 112)⟩,⟨⟨Z1143,(R (R Z5781 u106 106) u126 126),Z1143,Z1143⟩,⟨(R (R Z2660 u113 113) u123 123),(R Z7790 u64 64),(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,(R Z4174 u120 120),(R Z5157 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5210 u87 87) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1302,(R (R Z5830 u109 109) u126 126),Z1302,Z1302⟩,⟨(R u53 Z2736 53),(R (R (R Z7850 u46 46) u64 64) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R (R Z4286 u90 90) u112 112)⟩,⟨⟨Z302,(R (R Z5315 u90 90) u91 91),Z302,Z302⟩,⟨Z1570,Z6998,Z1570,Z1570⟩,(R (R Z3180 u58 58) u64 64),(R (R (R Z4776 u78 78) u87 87) u109 109)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z5471 u91 91) u106 106) u126 126),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1977,(R (R Z7392 u46 46) u110 110),Z1977,Z1977⟩,Z3619,(R (R Z4882 u78 78) u109 109)⟩,⟨⟨(R u4 Z984 4),(R Z5659 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2321,(R Z7626 u64 64),Z2321,Z2321⟩,Z3886,(R (R Z5014 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5230 u87 87),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1469,(R Z5865 u120 120),Z1469,Z1469⟩,(R u53 Z2762 53),(R Z4414 u126 126)⟩,⟨⟨(R u68 Z365 68),(R Z5354 u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u65 Z1689 65),Z7112,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z3261 u125 125),(R (R (R Z4797 u78 78) u90 90) u126 126)⟩,⟨⟨Z732,(R (R (R Z5495 u91 91) u114 114) u120 120),Z732,Z732⟩,⟨Z2027,(R (R Z7433 u16 16) u64 64),Z2027,Z2027⟩,Z3739,Z4910⟩,⟨⟨(R u53 Z1039 53),(R (R Z5710 u106 106) u112 112),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2417,(R Z7666 u64 64),Z2417,Z2417⟩,(R Z4054 u87 87),(R Z5062 u87 87)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5261 u87 87) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1504 32),Z6819,(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2871,(R (R Z4636 u109 109) u120 120)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z5393 u90 90) u109 109) u120 120),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1814,(R Z7187 u64 64),Z1814,Z1814⟩,Z3424,(R (R Z4816 u78 78) u106 106)⟩,⟨⟨Z752,(R Z5535 u112 112),Z752,Z752⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z7473 u16 16) u64 64),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3789,(R Z4938 u90 90)⟩,⟨⟨Z1118,(R Z5749 u120 120),Z1118,Z1118⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z7706,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z4104,(R Z5091 u91 91)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5287 u87 87) u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R Z6928 u46 46) u110 110),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩,(R u57 Z3014 57),(R Z4730 u126 126)⟩,⟨⟨(R u4 Z555 4),(R (R Z5427 u91 91) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u53 Z1879 53),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z3566,(R (R Z4855 u78 78) u120 120)⟩,⟨⟨Z882,(R Z5565 u109 109),Z882,Z882⟩,⟨Z2224,Z7540,Z2224,Z2224⟩,Z3861,(R (R Z4964 u91 91) u126 126)⟩,⟨⟨Z1153,(R Z5791 u109 109),Z1153,Z1153⟩,⟨Z2667,Z7797,Z2667,Z2667⟩,(R Z4198 u87 87),(R (R Z5172 u112 112) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5214 u87 87) u91 91) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1346,(R (R (R Z5839 u112 112) u114 114) u120 120),Z1346,Z1346⟩,(R u117 Z2744 117),(R (R Z4306 u90 90) u126 126)⟩,⟨⟨Z316,(R (R (R Z5320 u90 90) u91 91) u112 112),Z316,Z316⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),Z7010,(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,Z3211,(R (R Z4783 u78 78) u87 87)⟩,⟨⟨Z658,(R (R Z5477 u91 91) u120 120),Z658,Z658⟩,⟨Z1995,(R (R (R Z7407 u16 16) u46 46) u110 110),Z1995,Z1995⟩,Z3677,(R (R (R Z4887 u78 78) u112 112) u126 126)⟩,⟨⟨(R u68 Z1004 68),(R Z5673 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2404,Z7643,Z2404,Z2404⟩,(R (R Z3988 u78 78) u90 90),(R Z5027 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5247 u87 87),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1473,Z6377,Z1473,Z1473⟩,(R u53 Z2808 53),(R Z4498 u120 120)⟩,⟨⟨(R u68 Z372 68),(R (R Z5361 u90 90) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1760 u106 106),(R (R Z7124 u46 46) u110 110),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z3331,(R (R Z4802 u78 78) u91 91)⟩,⟨⟨Z737,(R Z5502 u91 91),Z737,Z737⟩,⟨Z2032,(R Z7441 u16 16),Z2032,Z2032⟩,Z3759,Z4916⟩,⟨⟨(R u117 Z1067 117),(R Z5721 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2444,(R (R Z7674 u46 46) u110 110),Z2444,Z2444⟩,(R Z4061 u91 91),(R (R Z5066 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5271 u87 87) u106 106) u114 114),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1511 32),Z6839,(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R Z2883 u64 64),(R (R Z4658 u112 112) u120 120)⟩,⟨⟨Z515,(R (R (R Z5401 u90 90) u112 112) u126 126),Z515,Z515⟩,⟨(R u4 Z1836 4),(R (R (R Z7198 u16 16) u46 46) u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z3467,(R (R Z4820 u78 78) u114 114)⟩,⟨⟨Z756,(R Z5546 u106 106),Z756,Z756⟩,⟨Z2151,(R (R Z7482 u16 16) u64 64),Z2151,Z2151⟩,Z3823,(R (R Z4948 u90 90) u120 120)⟩,⟨⟨Z1127,(R (R (R Z5764 u106 106) u109 109) u120 120),Z1127,Z1127⟩,⟨(R Z2581 u58 58),(R (R (R Z7729 u46 46) u64 64) u110 110),(R Z2581 u58 58),(R Z2581 u58 58)⟩,(R Z4116 u126 126),(R (R Z5098 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5293 u87 87) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1556 32),(R (R (R Z6942 u16 16) u46 46) u110 110),(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u124 (R u122 Z3091 122) 124),(R (R Z4747 u78 78) u120 120)⟩,⟨⟨(R u68 Z580 68),(R (R Z5448 u91 91) u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u117 Z1903 117),(R Z7304 u16 16),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3577,(R (R (R Z4860 u78 78) u106 106) u109 109)⟩,⟨⟨Z917,(R Z5571 u112 112),Z917,Z917⟩,⟨(R (R Z2241 u105 105) u123 123),(R (R Z7574 u46 46) u110 110),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3874,Z4970⟩,⟨⟨(R u32 Z1184 32),(R (R Z5798 u112 112) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u124 Z2701 124),Z7806,(R u124 Z2701 124),(R u124 Z2701 124)⟩,(R (R Z4228 u87 87) u112 112),(R Z5182 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5218 u87 87) u91 91) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1363,(R (R Z5845 u112 112) u126 126),Z1363,Z1363⟩,(R u53 Z2754 53),(R Z4322 u91 91)⟩,⟨⟨(R Z332 u87 87),(R Z5329 u90 90),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u32 Z1608 32),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R Z3235 u64 64),(R (R Z4788 u78 78) u90 90)⟩,⟨⟨Z716,(R (R (R Z5482 u91 91) u109 109) u114 114),Z716,Z716⟩,⟨Z2004,(R (R Z7422 u16 16) u64 64),Z2004,Z2004⟩,Z3710,(R (R Z4894 u78 78) u120 120)⟩,⟨⟨(R u68 Z1013 68),(R (R Z5683 u109 109) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2408,(R Z7651 u64 64),Z2408,Z2408⟩,(R Z4008 u78 78),(R (R Z5040 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5251 u87 87) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R (R Z6697 u46 46) u64 64) u110 110),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R u53 Z2818 53),(R Z4530 u114 114)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5374 u90 90) u106 106) u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1765,(R (R Z7141 u46 46) u110 110),Z1765,Z1765⟩,Z3351,(R (R (R Z4806 u78 78) u91 91) u112 112)⟩,⟨⟨Z741,Z5521,Z741,Z741⟩,⟨Z2044,(R Z7450 u16 16),Z2044,Z2044⟩,Z3763,(R (R Z4921 u87 87) u90 90)⟩,⟨⟨Z1103,(R (R Z5728 u109 109) u120 120),Z1103,Z1103⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z7681 u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z4067,(R (R Z5071 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5278 u87 87) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1515 32),(R (R Z6878 u46 46) u110 110),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u57 Z2922 57),(R (R Z4678 u114 114) u120 120)⟩,⟨⟨Z532,(R (R (R Z5413 u90 90) u120 120) u126 126),Z532,Z532⟩,⟨(R u68 Z1851 68),(R Z7226 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z3527,(R Z4825 u78 78)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z5552 u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z2189,(R (R Z7487 u16 16) u64 64),Z2189,Z2189⟩,Z3829,(R Z4954 u91 91)⟩,⟨⟨Z1134,(R (R (R Z5772 u106 106) u112 112) u126 126),Z1134,Z1134⟩,⟨Z2623,(R (R Z7759 u46 46) u110 110),Z2623,Z2623⟩,(R Z4130 u91 91),(R Z5113 u126 126)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5298 u87 87) u114 114),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1560 32),Z6965,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u124 Z3097 124),(R Z4754 u78 78)⟩,⟨⟨(R u68 Z589 68),(R (R Z5456 u91 91) u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1954,(R (R Z7339 u46 46) u110 110),Z1954,Z1954⟩,Z3593,(R (R Z4867 u78 78) u106 106)⟩,⟨⟨Z947,(R Z5579 u126 126),Z947,Z947⟩,⟨Z2249,Z7594,Z2249,Z2249⟩,Z3878,(R Z4977 u126 126)⟩,⟨⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R Z5812 u120 120) u126 126),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨(R u53 Z2724 53),(R Z7826 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R (R Z4238 u87 87) u120 120),(R (R (R Z5193 u87 87) u90 90) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5206 u87 87) u90 90) u126 126),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u57 Z1242 57),(R (R Z5822 u109 109) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u53 Z2731 53),(R Z7841 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R Z4258 u90 90)⟩,⟨⟨(R Z280 u78 78),(R (R (R Z5308 u87 87) u120 120) u126 126),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1566,(R Z6981 u64 64),Z1566,Z1566⟩,(R u57 (R u53 Z3122 53) 57),(R (R (R Z4769 u78 78) u87 87) u91 91)⟩,⟨⟨Z609,(R (R Z5464 u91 91) u106 106),Z609,Z609⟩,⟨(R Z1974 u110 110),(R Z7361 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3614,(R (R (R Z4877 u78 78) u109 109) u114 114)⟩,⟨⟨Z970,Z5654,Z970,Z970⟩,⟨(R Z2318 u46 46),(R Z7617 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3883,(R Z5008 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5226 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u32 Z1406 32),(R (R Z5855 u114 114) u126 126),(R u32 Z1406 32),(R u32 Z1406 32)⟩,(R u53 Z2759 53),(R (R Z4362 u91 91) u126 126)⟩,⟨⟨(R u4 Z341 4),(R (R Z5338 u90 90) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z7073 u16 16),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,(R (R Z3258 u123 123) u125 125),(R (R (R Z4793 u78 78) u90 90) u114 114)⟩,⟨⟨Z722,(R (R (R Z5490 u91 91) u112 112) u120 120),Z722,Z722⟩,⟨Z2024,(R Z7429 u16 16),Z2024,Z2024⟩,Z3735,(R Z4904 u87 87)⟩,⟨⟨(R u53 Z1032 53),(R Z5700 u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2413,(R Z7659 u64 64),Z2413,Z2413⟩,(R (R Z4036 u78 78) u120 120),(R Z5056 u126 126)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5258 u87 87) u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 Z1501 32),(R Z6783 u16 16),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u117 Z2843 117),(R (R Z4574 u106 106) u120 120)⟩,⟨⟨(R u65 Z424 65),(R (R Z5388 u90 90) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1802,(R (R Z7167 u46 46) u110 110),Z1802,Z1802⟩,Z3385,(R (R Z4812 u78 78) u91 91)⟩,⟨⟨Z746,(R Z5528 u120 120),Z746,Z746⟩,⟨(R Z2079 u120 120),(R Z7458 u16 16),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3784,(R (R Z4933 u87 87) u120 120)⟩,⟨⟨Z1115,(R Z5737 u112 112),Z1115,Z1115⟩,⟨(R (R Z2475 u46 46) u64 64),Z7694,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z4088,(R (R Z5084 u90 90) u120 120)⟩⟩,⟨⟨⟨Z175,(R Z5284 u87 87),Z175,Z175⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R Z6902 u16 16),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,(R u57 Z3011 57),(R (R Z4716 u120 120) u126 126)⟩,⟨⟨(R Z545 u91 91),(R (R Z5424 u91 91) u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u68 Z1863 68),Z7254,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z3538,(R (R Z4847 u78 78) u126 126)⟩,⟨⟨(R u65 Z843 65),(R Z5561 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2210,(R Z7511 u64 64),Z2210,Z2210⟩,Z3837,(R (R Z4960 u91 91) u114 114)⟩,⟨⟨Z1146,(R (R (R Z5784 u106 106) u120 120) u126 126),Z1146,Z1146⟩,⟨(R (R Z2661 u113 113) u123 123),(R (R Z7791 u46 46) u110 110),(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,(R Z4182 u126 126),(R Z5159 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5211 u87 87) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1305,(R (R (R Z5833 u109 109) u120 120) u126 126),Z1305,Z1305⟩,⟨(R u117 Z2737 117),(R (R (R Z7851 u46 46) u64 64) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R (R Z4290 u90 90) u114 114)⟩,⟨⟨Z303,(R (R (R Z5317 u90 90) u91 91) u106 106),Z303,Z303⟩,⟨Z1571,(R (R Z7005 u46 46) u110 110),Z1571,Z1571⟩,(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z4777 u78 78) u87 87) u112 112)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5473 u91 91) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1982,(R (R (R Z7394 u46 46) u64 64) u110 110),Z1982,Z1982⟩,Z3620,(R (R (R Z4883 u78 78) u112 112) u114 114)⟩,⟨⟨(R u4 Z990 4),(R Z5661 u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2401,Z7633,Z2401,Z2401⟩,(R Z3976 u78 78),(R (R Z5017 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5231 u87 87) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1470,(R Z5868 u126 126),Z1470,Z1470⟩,(R u117 Z2789 117),Z4470⟩,⟨⟨(R u68 Z366 68),(R (R Z5355 u90 90) u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u65 Z1692 65),(R (R Z7114 u46 46) u110 110),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z3263 u123 123) u125 125),(R (R Z4798 u78 78) u90 90)⟩,⟨⟨Z733,(R (R (R Z5497 u91 91) u114 114) u126 126),Z733,Z733⟩,⟨Z2028,(R Z7438 u16 16),Z2028,Z2028⟩,Z3741,(R Z4911 u106 106)⟩,⟨⟨(R u117 Z1056 117),(R (R Z5713 u106 106) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2418,Z7667,Z2418,Z2418⟩,(R Z4056 u87 87),(R (R Z5063 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5266 u87 87) u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1506,(R (R Z6825 u46 46) u110 110),Z1506,Z1506⟩,Z2878,(R Z4648 u109 109)⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z5395 u90 90) u109 109) u126 126),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1816,(R Z7190 u16 16),Z1816,Z1816⟩,Z3425,(R Z4817 u78 78)⟩,⟨⟨Z753,Z5537,Z753,Z753⟩,⟨(R u57 Z2086 57),(R (R (R Z7475 u16 16) u46 46) u110 110),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3801,(R Z4940 u90 90)⟩,⟨⟨Z1123,(R Z5752 u126 126),Z1123,Z1123⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7719 u46 46) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,(R Z4106 u120 120),(R (R Z5094 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u1 Z187 1),(R (R (R Z5288 u87 87) u109 109) u120 120),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1553,(R Z6934 u16 16),Z1553,Z1553⟩,(R u57 Z3015 57),(R (R Z4735 u78 78) u90 90)⟩,⟨⟨(R u4 Z566 4),(R (R Z5429 u91 91) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u53 Z1885 53),(R Z7297 u16 16),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z3570,(R (R Z4857 u78 78) u126 126)⟩,⟨⟨Z885,(R Z5567 u112 112),Z885,Z885⟩,⟨(R (R Z2236 u105 105) u123 123),Z7546,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3866,(R Z4965 u91 91)⟩,⟨⟨Z1154,(R (R Z5792 u109 109) u120 120),Z1154,Z1154⟩,⟨Z2673,Z7800,Z2673,Z2673⟩,(R Z4206 u87 87),(R Z5177 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5215 u87 87) u91 91) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1347,(R (R (R Z5841 u112 112) u114 114) u126 126),Z1347,Z1347⟩,(R u117 Z2745 117),(R (R Z4307 u90 90) u126 126)⟩,⟨⟨(R Z328 u87 87),(R (R (R Z5323 u90 90) u91 91) u120 120),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),Z7013,(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,(R Z3232 u64 64),(R (R (R Z4784 u78 78) u90 90) u91 91)⟩,⟨⟨Z660,(R (R Z5479 u91 91) u126 126),Z660,Z660⟩,⟨Z1998,(R Z7409 u16 16),Z1998,Z1998⟩,Z3683,(R (R Z4888 u78 78) u112 112)⟩,⟨⟨(R u68 Z1006 68),(R Z5676 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2405,Z7647,Z2405,Z2405⟩,(R (R Z3990 u78 78) u91 91),(R (R Z5032 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5248 u87 87) u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1476,Z6425,Z1476,Z1476⟩,(R u53 Z2809 53),(R Z4506 u126 126)⟩,⟨⟨(R u68 Z373 68),(R (R Z5366 u90 90) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1762 u106 106) u114 114),Z7128,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,Z3337,(R (R (R Z4803 u78 78) u91 91) u106 106)⟩,⟨⟨Z738,(R (R (R Z5504 u91 91) u120 120) u126 126),Z738,Z738⟩,⟨Z2033,(R (R Z7443 u16 16) u64 64),Z2033,Z2033⟩,Z3760,(R Z4917 u120 120)⟩,⟨⟨Z1076,(R Z5723 u126 126),Z1076,Z1076⟩,⟨Z2445,Z7676,Z2445,Z2445⟩,(R Z4063 u91 91),(R (R Z5067 u87 87) u114 114)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5273 u87 87) u106 106) u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1512 32),(R (R Z6844 u46 46) u110 110),(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R Z2884 u64 64),(R (R Z4660 u112 112) u120 120)⟩,⟨⟨Z519,(R (R Z5402 u90 90) u112 112),Z519,Z519⟩,⟨(R u4 Z1837 4),(R Z7199 u16 16),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z3491,(R Z4821 u78 78)⟩,⟨⟨Z757,(R (R Z5547 u106 106) u120 120),Z757,Z757⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z7483 u16 16) u46 46) u110 110),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3826,(R (R Z4950 u90 90) u126 126)⟩,⟨⟨Z1128,(R (R (R Z5766 u106 106) u109 109) u126 126),Z1128,Z1128⟩,⟨(R Z2582 u58 58),(R (R Z7737 u46 46) u110 110),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z4118,(R (R Z5100 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z5294 u87 87) u112 112) u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1557 32),(R Z6943 u16 16),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u124 (R u122 Z3092 122) 124),(R (R Z4749 u78 78) u126 126)⟩,⟨⟨(R u68 Z581 68),(R (R Z5452 u91 91) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u117 Z1907 117),(R (R Z7306 u16 16) u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z3586,(R (R (R Z4861 u78 78) u106 106) u112 112)⟩,⟨⟨Z935,(R Z5572 u114 114),Z935,Z935⟩,⟨Z2242,(R Z7577 u64 64),Z2242,Z2242⟩,Z3875,(R Z4971 u109 109)⟩,⟨⟨Z1186,(R (R Z5800 u112 112) u126 126),Z1186,Z1186⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z7807 u64 64),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,(R (R Z4230 u87 87) u114 114),(R Z5185 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5220 u87 87) u91 91) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1364,(R Z5846 u112 112),Z1364,Z1364⟩,(R u53 Z2755 53),(R (R Z4330 u91 91) u106 106)⟩,⟨⟨(R Z333 u87 87),(R Z5331 u90 90),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u32 Z1611 32),(R Z7035 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z3237,(R (R (R Z4789 u78 78) u90 90) u106 106)⟩,⟨⟨Z717,(R (R (R Z5484 u91 91) u109 109) u120 120),Z717,Z717⟩,⟨Z2008,(R Z7423 u16 16),Z2008,Z2008⟩,Z3713,(R (R Z4896 u78 78) u126 126)⟩,⟨⟨(R u68 Z1015 68),(R (R Z5685 u109 109) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2409,Z7654,Z2409,Z2409⟩,(R Z4016 u78 78),(R (R Z5045 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5253 u87 87),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1497 u125 125),(R (R Z6727 u46 46) u110 110),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u53 Z2819 53),(R Z4538 u120 120)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5375 u90 90) u106 106) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1782,Z7146,Z1782,Z1782⟩,Z3353,(R (R (R Z4807 u78 78) u91 91) u114 114)⟩,⟨⟨Z742,Z5523,Z742,Z742⟩,⟨Z2050,(R (R Z7452 u16 16) u64 64),Z2050,Z2050⟩,Z3776,(R (R Z4922 u87 87) u91 91)⟩,⟨⟨Z1104,(R (R Z5730 u109 109) u126 126),Z1104,Z1104⟩,⟨(R (R Z2449 u109 109) u112 112),(R (R Z7682 u46 46) u110 110),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z4068,(R Z5072 u87 87)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5279 u87 87) u114 114),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1516 32),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u57 Z2927 57),(R (R Z4686 u114 114) u126 126)⟩,⟨⟨(R Z540 u91 91),(R (R Z5414 u90 90) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u68 Z1857 68),Z7228,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z3530,(R Z4838 u78 78)⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5554,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z2195,(R (R Z7488 u16 16) u64 64),Z2195,Z2195⟩,Z3830,(R Z4955 u91 91)⟩,⟨⟨Z1135,(R (R Z5773 u106 106) u112 112),Z1135,Z1135⟩,⟨Z2634,(R (R Z7763 u46 46) u110 110),Z2634,Z2634⟩,Z4146,(R Z5136 u126 126)⟩⟩,⟨⟨⟨Z228,(R (R (R Z5299 u87 87) u114 114) u120 120),Z228,Z228⟩,⟨(R u32 Z1561 32),(R (R Z6967 u46 46) u110 110),(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R u124 Z3098 124),(R (R Z4760 u78 78) u109 109)⟩,⟨⟨(R u68 Z590 68),(R (R Z5457 u91 91) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1966,Z7343,Z1966,Z1966⟩,Z3594,(R (R Z4869 u78 78) u112 112)⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z5580,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u124 Z2276 124),(R (R Z7601 u46 46) u110 110),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3879,Z4993⟩,⟨⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R Z5813 u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨(R u53 Z2725 53),(R (R Z7827 u46 46) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R (R Z4240 u87 87) u120 120),(R (R Z5197 u87 87) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5207 u87 87) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z5826 u109 109) u114 114) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u53 Z2732 53),(R (R (R Z7845 u46 46) u64 64) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R Z4270 u90 90)⟩,⟨⟨Z281,(R (R Z5309 u87 87) u120 120),Z281,Z281⟩,⟨Z1567,Z6986,Z1567,Z1567⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4773 u78 78) u87 87)⟩,⟨⟨Z615,(R (R (R Z5465 u91 91) u106 106) u109 109),Z615,Z615⟩,⟨(R Z1975 u110 110),(R (R Z7366 u46 46) u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3615,(R (R (R Z4879 u78 78) u109 109) u120 120)⟩,⟨⟨(R u4 Z976 4),(R Z5655 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2319 u46 46),Z7620,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3884,(R Z5010 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5227 u87 87) u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1418 u60 60),(R (R (R Z5858 u114 114) u120 120) u126 126),(R Z1418 u60 60),(R Z1418 u60 60)⟩,(R u53 Z2760 53),(R Z4406 u120 120)⟩,⟨⟨(R u4 Z353 4),(R Z5339 u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R (R Z7078 u16 16) u46 46) u110 110),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,(R (R Z3259 u123 123) u125 125),(R (R Z4794 u78 78) u90 90)⟩,⟨⟨Z723,(R (R (R Z5492 u91 91) u112 112) u126 126),Z723,Z723⟩,⟨Z2025,(R (R (R Z7430 u16 16) u46 46) u110 110),Z2025,Z2025⟩,Z3737,(R Z4906 u91 91)⟩,⟨⟨(R u53 Z1036 53),(R (R Z5703 u120 120) u126 126),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2415,Z7661,Z2415,Z2415⟩,(R (R Z4044 u78 78) u126 126),(R (R Z5057 u87 87) u90 90)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5259 u87 87),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1502 32),(R (R (R Z6789 u16 16) u46 46) u110 110),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u117 Z2844 117),(R (R Z4576 u106 106) u120 120)⟩,⟨⟨Z459,(R Z5389 u90 90),Z459,Z459⟩,⟨Z1805,(R (R (R Z7169 u46 46) u64 64) u110 110),Z1805,Z1805⟩,Z3390,(R Z4814 u78 78)⟩,⟨⟨Z747,(R Z5530 u126 126),Z747,Z747⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z7460 u16 16) u64 64),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3786,(R (R Z4935 u87 87) u126 126)⟩,⟨⟨Z1116,(R Z5745 u126 126),Z1116,Z1116⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z7696 u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,(R Z4092 u109 109),(R (R Z5086 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z5285 u87 87) u109 109) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),Z6907,(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,(R u57 Z3012 57),(R Z4718 u120 120)⟩,⟨⟨(R u4 Z548 4),(R (R Z5425 u91 91) u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1871,(R (R Z7261 u46 46) u110 110),Z1871,Z1871⟩,Z3539,(R (R Z4851 u78 78) u109 109)⟩,⟨⟨(R u65 Z849 65),(R (R Z5562 u109 109) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2212,(R (R Z7527 u46 46) u110 110),Z2212,Z2212⟩,Z3840,(R Z4961 u91 91)⟩,⟨⟨Z1151,(R (R Z5785 u106 106) u120 120),Z1151,Z1151⟩,⟨(R (R Z2665 u113 113) u123 123),(R (R (R Z7793 u46 46) u64 64) u110 110),(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,(R (R Z4190 u87 87) u90 90),(R (R Z5166 u109 109) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5212 u87 87) u91 91) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1310 u58 58),(R (R Z5834 u109 109) u120 120),(R Z1310 u58 58),(R Z1310 u58 58)⟩,(R u117 Z2740 117),(R (R Z4298 u90 90) u120 120)⟩,⟨⟨Z304,(R (R Z5318 u90 90) u91 91),Z304,Z304⟩,⟨Z1573,(R Z7008 u64 64),Z1573,Z1573⟩,(R (R Z3182 u46 46) u64 64),(R (R (R Z4780 u78 78) u87 87) u120 120)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5474 u91 91) u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1984,(R Z7396 u64 64),Z1984,Z1984⟩,Z3651,(R (R Z4884 u78 78) u112 112)⟩,⟨⟨(R u68 Z999 68),(R (R Z5670 u106 106) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2402,Z7634,Z2402,Z2402⟩,(R (R Z3984 u78 78) u87 87),(R (R Z5019 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5233 u87 87) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1471,(R (R Z5871 u120 120) u126 126),Z1471,Z1471⟩,Z2806,(R Z4486 u112 112)⟩,⟨⟨(R u68 Z367 68),(R (R Z5356 u90 90) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1712,(R Z7117 u64 64),Z1712,Z1712⟩,(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),(R (R Z4799 u78 78) u91 91)⟩,⟨⟨Z734,(R (R Z5498 u91 91) u114 114),Z734,Z734⟩,⟨Z2029,(R Z7439 u16 16),Z2029,Z2029⟩,Z3756,Z4912⟩,⟨⟨(R u117 Z1058 117),(R Z5717 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2419,(R (R Z7669 u46 46) u110 110),Z2419,Z2419⟩,(R Z4058 u90 90),(R Z5064 u87 87)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5267 u87 87),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1507,Z6829,Z1507,Z1507⟩,(R Z2880 u64 64),(R (R Z4650 u112 112) u114 114)⟩,⟨⟨Z512,(R (R Z5396 u90 90) u109 109),Z512,Z512⟩,⟨Z1817,(R Z7192 u16 16),Z1817,Z1817⟩,Z3427,(R (R Z4818 u78 78) u109 109)⟩,⟨⟨Z754,(R Z5538 u120 120),Z754,Z754⟩,⟨(R u57 Z2089 57),(R (R Z7478 u16 16) u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3803,(R Z4941 u90 90)⟩,⟨⟨Z1125,(R (R Z5754 u106 106) u112 112),Z1125,Z1125⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7722 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,(R Z4108 u120 120),(R (R Z5095 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5290 u87 87) u109 109) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1554 32),(R Z6936 u16 16),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u124 (R u122 Z3089 122) 124),(R (R Z4736 u78 78) u91 91)⟩,⟨⟨(R u68 Z574 68),(R Z5443 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u53 Z1888 53),(R Z7298 u16 16),(R u53 Z1888 53),(R u53 Z1888 53)⟩,Z3572,(R Z4858 u78 78)⟩,⟨⟨Z887,(R (R Z5568 u112 112) u120 120),Z887,Z887⟩,⟨(R (R Z2238 u105 105) u123 123),Z7554,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3868,Z4967⟩,⟨⟨Z1155,(R (R Z5794 u109 109) u126 126),Z1155,Z1155⟩,⟨Z2679,(R (R Z7804 u46 46) u110 110),Z2679,Z2679⟩,(R Z4210 u87 87),(R (R Z5179 u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5216 u87 87) u91 91) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1349,(R (R Z5842 u112 112) u114 114),Z1349,Z1349⟩,(R u117 Z2751 117),(R Z4310 u90 90)⟩,⟨⟨Z329,(R (R (R Z5325 u90 90) u91 91) u126 126),Z329,Z329⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z7026 u64 64),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R Z3233 u64 64),(R (R Z4785 u78 78) u90 90)⟩,⟨⟨Z669,(R Z5480 u91 91),Z669,Z669⟩,⟨Z2000,(R (R Z7410 u16 16) u64 64),Z2000,Z2000⟩,Z3684,(R (R (R Z4892 u78 78) u114 114) u126 126)⟩,⟨⟨(R u68 Z1008 68),(R Z5678 u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2406,(R (R Z7648 u46 46) u110 110),Z2406,Z2406⟩,(R (R Z3992 u78 78) u91 91),(R (R Z5034 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5249 u87 87),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1481,Z6457,Z1481,Z1481⟩,(R u53 Z2810 53),(R Z4524 u109 109)⟩,⟨⟨(R u68 Z377 68),(R (R Z5369 u90 90) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z7133 u46 46) u110 110),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,Z3339,(R (R Z4804 u78 78) u91 91)⟩,⟨⟨Z739,(R (R Z5505 u91 91) u120 120),Z739,Z739⟩,⟨Z2038,(R Z7444 u16 16),Z2038,Z2038⟩,Z3761,(R Z4919 u126 126)⟩,⟨⟨Z1098,Z5724,Z1098,Z1098⟩,⟨Z2446,(R Z7677 u64 64),Z2446,Z2446⟩,(R Z4064 u91 91),(R Z5068 u87 87)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5275 u87 87) u106 106) u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1513 32),(R (R Z6852 u46 46) u110 110),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R Z2885 u64 64),(R (R Z4665 u112 112) u126 126)⟩,⟨⟨Z523,(R (R (R Z5406 u90 90) u114 114) u126 126),Z523,Z523⟩,⟨(R u4 Z1838 4),(R (R Z7201 u16 16) u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z3501,(R (R Z4822 u78 78) u120 120)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5549 u106 106) u126 126),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R (R Z7484 u16 16) u46 46) u110 110),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3827,(R Z4951 u90 90)⟩,⟨⟨Z1130,(R (R (R Z5768 u106 106) u112 112) u114 114),Z1130,Z1130⟩,⟨(R Z2585 u58 58),(R Z7740 u64 64),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z4120,(R Z5109 u114 114)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R Z5296 u87 87) u112 112) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1558 32),(R (R Z6945 u16 16) u64 64),(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u124 Z3095 124),(R (R Z4752 u78 78) u90 90)⟩,⟨⟨(R u68 Z583 68),(R (R Z5454 u91 91) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1924,(R Z7331 u64 64),Z1924,Z1924⟩,Z3589,(R (R (R Z4864 u78 78) u106 106) u120 120)⟩,⟨⟨Z938,(R (R Z5573 u114 114) u120 120),Z938,Z938⟩,⟨Z2243,(R (R Z7584 u46 46) u110 110),Z2243,Z2243⟩,Z3876,(R Z4973 u114 114)⟩,⟨⟨(R u32 Z1191 32),(R Z5801 u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u53 Z2721 53),(R (R Z7812 u46 46) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,(R Z4234 u87 87),(R (R Z5188 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5221 u87 87) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1367,(R (R (R Z5848 u112 112) u120 120) u126 126),Z1367,Z1367⟩,(R u53 Z2756 53),(R (R Z4346 u91 91) u114 114)⟩,⟨⟨Z334,(R (R Z5332 u90 90) u109 109),Z334,Z334⟩,⟨(R u32 (R Z1627 u16 16) 32),(R Z7053 u16 16),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,Z3245,(R (R Z4790 u78 78) u90 90)⟩,⟨⟨Z718,(R (R (R Z5486 u91 91) u109 109) u126 126),Z718,Z718⟩,⟨Z2010,(R Z7424 u16 16),Z2010,Z2010⟩,Z3719,(R (R (R Z4899 u78 78) u120 120) u126 126)⟩,⟨⟨Z1018,(R (R Z5691 u112 112) u126 126),Z1018,Z1018⟩,⟨Z2410,Z7655,Z2410,Z2410⟩,(R (R Z4018 u78 78) u109 109),(R Z5049 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5254 u87 87) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z6733 u16 16),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u53 Z2820 53),(R Z4546 u126 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z5382 u90 90) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1787,Z7152,Z1787,Z1787⟩,Z3373,(R (R Z4808 u78 78) u91 91)⟩,⟨⟨Z743,(R Z5524 u109 109),Z743,Z743⟩,⟨Z2053,(R Z7455 u16 16),Z2053,Z2053⟩,Z3778,(R Z4926 u87 87)⟩,⟨⟨Z1105,(R Z5731 u109 109),Z1105,Z1105⟩,⟨(R (R Z2450 u109 109) u112 112),(R (R (R Z7684 u46 46) u64 64) u110 110),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z4076,(R Z5077 u90 90)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5280 u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1518,(R Z6882 u64 64),Z1518,Z1518⟩,(R u57 Z2928 57),(R Z4690 u114 114)⟩,⟨⟨Z541,(R (R Z5417 u90 90) u126 126),Z541,Z541⟩,⟨(R u68 Z1859 68),(R (R Z7234 u46 46) u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z3531,(R Z4840 u78 78)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5555 u120 120),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z2196,Z7495,Z2196,Z2196⟩,Z3832,(R Z4957 u91 91)⟩,⟨⟨Z1137,(R (R (R Z5775 u106 106) u114 114) u120 120),Z1137,Z1137⟩,⟨Z2635,(R (R (R Z7765 u46 46) u64 64) u110 110),Z2635,Z2635⟩,(R Z4162 u112 112),(R Z5142 u114 114)⟩⟩,⟨⟨⟨Z249,(R (R (R Z5301 u87 87) u114 114) u126 126),Z249,Z249⟩,⟨(R u32 Z1562 32),(R Z6970 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u124 (R Z3103 u123 123) 124),(R (R Z4762 u78 78) u114 114)⟩,⟨⟨Z599,(R (R Z5458 u91 91) u114 114),Z599,Z599⟩,⟨(R Z1971 u110 110),(R (R Z7349 u46 46) u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3595,(R (R Z4872 u78 78) u120 120)⟩,⟨⟨(R Z967 u91 91),(R (R Z5582 u120 120) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u124 Z2278 124),Z7602,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3880,(R Z4994 u109 109)⟩,⟨⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5816 u126 126),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨(R u53 Z2726 53),(R (R Z7833 u46 46) u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R (R Z4246 u87 87) u126 126),(R (R (R Z5198 u87 87) u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5208 u87 87) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1300,(R (R Z5828 u109 109) u120 120),Z1300,Z1300⟩,⟨(R u53 Z2735 53),(R Z7847 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R (R Z4282 u90 90) u109 109)⟩,⟨⟨Z301,(R (R Z5312 u87 87) u126 126),Z301,Z301⟩,⟨Z1568,(R (R Z6997 u46 46) u110 110),Z1568,Z1568⟩,(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R Z4775 u78 78) u87 87)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z5469 u91 91) u106 106) u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1976 u110 110),(R (R Z7384 u46 46) u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3617,(R (R (R Z4881 u78 78) u109 109) u126 126)⟩,⟨⟨(R u4 Z980 4),(R Z5656 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2320 u46 46),(R Z7622 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3885,(R (R Z5013 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5228 u87 87) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R Z5864 u120 120) u126 126),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,(R u53 Z2761 53),(R Z4408 u120 120)⟩,⟨⟨(R u68 Z361 68),(R Z5352 u90 90),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u1 Z1663 1),Z7108,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z3260 u123 123) u125 125),(R (R (R Z4795 u78 78) u90 90) u120 120)⟩,⟨⟨(R Z729 u16 16),(R (R Z5493 u91 91) u112 112),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z2026,(R Z7431 u16 16),Z2026,Z2026⟩,Z3738,Z4909⟩,⟨⟨(R u53 Z1038 53),(R Z5707 u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2416,(R (R Z7663 u46 46) u110 110),Z2416,Z2416⟩,Z4052,(R (R Z5058 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5260 u87 87) u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1503 32),(R (R Z6792 u16 16) u64 64),(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u117 Z2846 117),(R (R Z4624 u109 109) u112 112)⟩,⟨⟨Z461,(R (R (R Z5390 u90 90) u109 109) u112 112),Z461,Z461⟩,⟨Z1808,(R Z7173 u16 16),Z1808,Z1808⟩,Z3413,(R Z4815 u78 78)⟩,⟨⟨Z748,Z5531,Z748,Z748⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R (R Z7464 u16 16) u46 46) u110 110),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3787,(R Z4936 u87 87)⟩,⟨⟨Z1117,(R (R Z5748 u120 120) u126 126),Z1117,Z1117⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z7701 u46 46) u110 110),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,(R Z4096 u112 112),(R Z5088 u91 91)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5286 u87 87) u109 109) u114 114),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R Z6917 u16 16),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,(R u57 Z3013 57),(R Z4720 u120 120)⟩,⟨⟨(R u4 Z554 4),(R Z5426 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u53 Z1874 53),(R Z7282 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z3540,(R (R Z4852 u78 78) u112 112)⟩,⟨⟨Z864,(R (R Z5564 u109 109) u126 126),Z864,Z864⟩,⟨Z2215,Z7533,Z2215,Z2215⟩,Z3854,(R (R Z4962 u91 91) u120 120)⟩,⟨⟨Z1152,(R (R Z5789 u109 109) u112 112),Z1152,Z1152⟩,⟨Z2666,(R Z7795 u64 64),Z2666,Z2666⟩,(R (R Z4194 u87 87) u91 91),(R (R Z5168 u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5213 u87 87) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1311 u58 58),(R (R Z5837 u109 109) u126 126),(R Z1311 u58 58),(R Z1311 u58 58)⟩,(R u117 Z2741 117),(R (R Z4305 u90 90) u126 126)⟩,⟨⟨Z307,(R (R (R Z5319 u90 90) u91 91) u109 109),Z307,Z307⟩,⟨Z1595,Z7009,Z1595,Z1595⟩,(R (R Z3183 u46 46) u58 58),(R (R (R Z4782 u78 78) u87 87) u126 126)⟩,⟨⟨Z657,(R Z5476 u91 91),Z657,Z657⟩,⟨Z1986,(R Z7399 u16 16),Z1986,Z1986⟩,Z3675,(R (R (R Z4885 u78 78) u112 112) u120 120)⟩,⟨⟨(R u68 Z1002 68),(R Z5672 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2403,Z7637,Z2403,Z2403⟩,(R (R Z3986 u78 78) u90 90),(R Z5025 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5234 u87 87),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1472,Z6077,Z1472,Z1472⟩,(R u53 Z2807 53),(R Z4488 u112 112)⟩,⟨⟨(R u68 Z371 68),(R (R Z5359 u90 90) u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1729,Z7118,Z1729,Z1729⟩,Z3317,(R (R Z4801 u78 78) u91 91)⟩,⟨⟨Z735,(R (R Z5499 u91 91) u120 120),Z735,Z735⟩,⟨Z2030,(R (R (R Z7440 u16 16) u46 46) u110 110),Z2030,Z2030⟩,Z3758,(R Z4913 u109 109)⟩,⟨⟨(R u117 Z1059 117),(R Z5718 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2421,(R Z7672 u64 64),Z2421,Z2421⟩,(R Z4060 u90 90),(R (R Z5065 u87 87) u109 109)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5270 u87 87) u106 106) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1510,(R (R Z6835 u46 46) u110 110),Z1510,Z1510⟩,(R Z2881 u64 64),(R Z4656 u112 112)⟩,⟨⟨Z514,(R (R (R Z5399 u90 90) u112 112) u120 120),Z514,Z514⟩,⟨(R u4 Z1822 4),(R Z7193 u16 16),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z3428,(R (R Z4819 u78 78) u112 112)⟩,⟨⟨Z755,(R (R Z5544 u106 106) u112 112),Z755,Z755⟩,⟨(R u57 Z2095 57),(R (R (R Z7479 u16 16) u46 46) u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3806,(R (R Z4945 u90 90) u112 112)⟩,⟨⟨Z1126,(R (R (R Z5761 u106 106) u109 109) u112 112),Z1126,Z1126⟩,⟨Z2576,(R (R Z7727 u46 46) u110 110),Z2576,Z2576⟩,(R Z4114 u126 126),(R (R Z5096 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5291 u87 87) u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1555 32),(R Z6937 u16 16),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u124 (R u122 Z3090 122) 124),(R Z4739 u78 78)⟩,⟨⟨(R u68 Z577 68),(R Z5445 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u117 Z1900 117),(R (R (R Z7303 u16 16) u46 46) u110 110),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3574,(R (R Z4859 u78 78) u106 106)⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z5570 u112 112) u126 126),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R Z2240 u123 123),Z7568,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3873,Z4968⟩,⟨⟨Z1182,(R Z5795 u109 109),Z1182,Z1182⟩,⟨(R u124 Z2700 124),Z7805,(R u124 Z2700 124),(R u124 Z2700 124)⟩,(R (R Z4226 u87 87) u112 112),(R (R Z5181 u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5217 u87 87) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1358,(R (R Z5843 u112 112) u120 120),Z1358,Z1358⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4314 u91 91)⟩,⟨⟨(R Z330 u87 87),(R (R Z5326 u90 90) u91 91),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R Z7031 u46 46) u110 110),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,(R Z3234 u64 64),(R (R Z4787 u78 78) u90 90)⟩,⟨⟨Z705,(R (R (R Z5481 u91 91) u109 109) u112 112),Z705,Z705⟩,⟨Z2003,(R (R (R Z7419 u16 16) u46 46) u110 110),Z2003,Z2003⟩,Z3691,(R (R Z4893 u78 78) u114 114)⟩,⟨⟨(R u68 Z1010 68),Z5679,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2407,Z7649,Z2407,Z2407⟩,(R Z3996 u78 78),(R (R Z5038 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5250 u87 87) u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1495 u89 89) u125 125),Z6469,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R u53 Z2817 53),(R Z4526 u112 112)⟩,⟨⟨(R u68 Z378 68),(R (R Z5371 u90 90) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z7136 u64 64),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,Z3341,(R (R (R Z4805 u78 78) u91 91) u109 109)⟩,⟨⟨Z740,(R (R Z5508 u91 91) u126 126),Z740,Z740⟩,⟨Z2040,(R (R (R Z7449 u16 16) u46 46) u110 110),Z2040,Z2040⟩,Z3762,Z4920⟩,⟨⟨Z1100,(R (R Z5725 u109 109) u112 112),Z1100,Z1100⟩,⟨Z2447,(R (R Z7678 u46 46) u110 110),Z2447,Z2447⟩,Z4065,(R (R Z5069 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5277 u87 87) u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1514 32),(R (R Z6870 u46 46) u110 110),(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R u57 Z2921 57),(R Z4672 u112 112)⟩,⟨⟨Z526,(R (R Z5410 u90 90) u126 126),Z526,Z526⟩,⟨(R u68 Z1848 68),(R (R Z7223 u46 46) u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z3503,(R (R Z4824 u78 78) u126 126)⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z5551 u109 109),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R (R Z7485 u16 16) u46 46) u64 64) u110 110),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3828,(R Z4952 u91 91)⟩,⟨⟨Z1132,(R (R (R Z5770 u106 106) u112 112) u120 120),Z1132,Z1132⟩,⟨Z2613,(R (R Z7755 u46 46) u110 110),Z2613,Z2613⟩,(R Z4122 u87 87),Z5110⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5297 u87 87) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1559 32),Z6953,(R u32 Z1559 32),(R u32 Z1559 32)⟩,(R u124 Z3096 124),(R (R Z4753 u78 78) u91 91)⟩,⟨⟨(R u68 Z587 68),(R Z5455 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1945 u46 46),Z7333,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3591,(R (R (R Z4866 u78 78) u106 106) u126 126)⟩,⟨⟨Z941,(R Z5577 u120 120),Z941,Z941⟩,⟨Z2244,(R (R Z7593 u46 46) u110 110),Z2244,Z2244⟩,Z3877,Z4974⟩,⟨⟨(R u32 Z1197 32),(R (R Z5803 u114 114) u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u53 Z2722 53),(R Z7822 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R Z4236 u87 87),(R Z5189 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5224 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1395 32),(R (R Z5849 u112 112) u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u53 Z2757 53),(R Z4350 u91 91)⟩,⟨⟨(R u4 Z335 4),(R (R Z5333 u90 90) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z7070 u16 16),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,Z3246,(R (R (R Z4791 u78 78) u90 90) u109 109)⟩,⟨⟨Z719,(R (R Z5487 u91 91) u109 109),Z719,Z719⟩,⟨Z2016,(R Z7425 u16 16),Z2016,Z2016⟩,Z3721,(R (R Z4900 u78 78) u120 120)⟩,⟨⟨Z1023,(R Z5692 u112 112),Z1023,Z1023⟩,⟨Z2411,(R (R Z7656 u46 46) u110 110),Z2411,Z2411⟩,(R (R Z4024 u78 78) u112 112),(R (R Z5052 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5256 u87 87) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z6764 u16 16),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R u53 Z2821 53),Z4552⟩,⟨⟨(R u65 Z415 65),(R (R Z5383 u90 90) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1796,(R (R Z7159 u46 46) u110 110),Z1796,Z1796⟩,Z3375,(R (R (R Z4809 u78 78) u91 91) u120 120)⟩,⟨⟨Z744,(R Z5525 u112 112),Z744,Z744⟩,⟨Z2060,(R Z7456 u16 16),Z2060,Z2060⟩,Z3780,(R (R Z4929 u87 87) u109 109)⟩,⟨⟨Z1113,(R (R Z5734 u112 112) u120 120),Z1113,Z1113⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z7686 u64 64),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z4080,(R Z5079 u90 90)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5281 u87 87) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1519,Z6895,Z1519,Z1519⟩,(R (R u57 Z2929 57) u58 58),(R Z4702 u126 126)⟩,⟨⟨(R Z543 u91 91),(R Z5419 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u68 Z1860 68),(R (R Z7244 u46 46) u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3534,(R (R Z4841 u78 78) u109 109)⟩,⟨⟨(R u1 Z814 1),Z5558,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2198,Z7502,Z2198,Z2198⟩,Z3833,(R (R Z4958 u91 91) u109 109)⟩,⟨⟨Z1141,(R (R Z5779 u106 106) u120 120),Z1141,Z1141⟩,⟨Z2639,(R Z7767 u64 64),Z2639,Z2639⟩,(R Z4166 u114 114),(R Z5146 u126 126)⟩⟩,⟨⟨⟨Z251,(R (R Z5303 u87 87) u120 120),Z251,Z251⟩,⟨(R u32 Z1563 32),Z6972,(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4764 u78 78) u120 120)⟩,⟨⟨Z603,(R (R Z5460 u91 91) u120 120),Z603,Z603⟩,⟨(R Z1972 u110 110),Z7353,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3596,(R (R Z4874 u78 78) u126 126)⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z5583 u120 120),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z7604 u64 64),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3881,(R Z5000 u126 126)⟩,⟨⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5819 u109 109) u112 112) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u53 Z2728 53),(R (R Z7837 u46 46) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,(R Z4250 u87 87),(R (R (R Z5201 u87 87) u90 90) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16163 ok16163)
