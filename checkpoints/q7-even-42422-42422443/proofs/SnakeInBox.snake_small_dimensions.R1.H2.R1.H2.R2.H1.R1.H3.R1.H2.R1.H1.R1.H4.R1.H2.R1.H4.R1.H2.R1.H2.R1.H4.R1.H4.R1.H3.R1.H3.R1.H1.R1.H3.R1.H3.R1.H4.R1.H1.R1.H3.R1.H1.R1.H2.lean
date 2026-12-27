import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s26855 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 12416524455) (lf 9371783753541599313964) (lf 12416524455) (lf 12416524455)) (node (lf 51132458688581) (lf 2056380) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523735143) (lf 101166076067876) (lf 8523735143) (lf 8523735143))) (node (node (lf 1006739467) (lf 95666437914670) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 7896125300132025040954) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432137) (lf 8117423153333391573004) (lf 14027432137) (lf 14027432137)) (node (lf 16712114357) (lf 14899871824) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013707411) (lf 1035945570965700694) (lf 12013707411) (lf 12013707411)) (node (lf 12819259543) (lf 9372063008604333998182) (lf 12819259543) (lf 12819259543)) (node (lf 12691900403601495359512) (lf 846761402273316884) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 9408965512754617893054)) (node (node (lf 51129237020685) (lf 95664222879772) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228259873) (lf 124809469181978) (lf 4228259873) (lf 4228259873)) (node (lf 57731273252903) (lf 7010483408616565243930) (lf 57731273252903) (lf 57731273252903)) (lf 3522881))) (node (node (node (lf 1335435) (lf 98964972404743) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 1035922479141126188) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323533) (lf 1044959922616074328) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040927409) (lf 999903582692556848) (lf 16040927409) (lf 16040927409))) (node (node (lf 42334217805837) (lf 1035926877187244037) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288702993) (lf 963882476483821644) (lf 3288702993) (lf 3288702993)) (node (lf 14564352149) (lf 81373390077966) (lf 14564352149) (lf 14564352149)) (lf 2089207)) (node (node (lf 810731505810817156) (lf 138547525812314) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511308765289616048152) (lf 1022398488803180558) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12765696388745191374922) (lf 990895282047385620) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3293453)) (node (node (lf 1288063580436119566) (lf 927843783054671900) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 11953940561512800755716) (lf 1022438072430329888) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66527500754985) (lf 8117423161029972967450) (lf 66527500754985) (lf 66527500754985)) (lf 3260753))) (node (node (node (lf 188423) (lf 8926298140) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 927837186790375470) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300615) (lf 78074720927756) (lf 114912858300615) (lf 114912858300615)) (node (lf 974947) (lf 114361557975096) (lf 974947) (lf 974947))) (node (node (lf 783705509597364358) (lf 1135009369605242938) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1532083) (lf 8486466157483194499150) (lf 1532083) (lf 1532083)) (node (lf 1098997070428668052) (lf 7674566188674247294990) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 1121531563521933528)) (node (node (lf 5973155865) (lf 1135033558256893957) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648923) (lf 1022408384810631188) (lf 103916399648923) (lf 103916399648923)) (node (lf 17114587343) (lf 8117261029244364079126) (lf 17114587343) (lf 17114587343)) (lf 3408159)) (node (node (lf 88253503491431971867082756) (lf 963883575726948380) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 1022424878693253158) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 999900283083882528) (lf 811051) (lf 811051)) (lf 3539291))) (node (node (node (lf 1187975) (lf 94566926204972) (lf 1187975) (lf 1187975)) (node (lf 26941189316623) (lf 8486430114392524308532) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297806) (lf 846764700271378444) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056419) (lf 999907981678657598) (lf 2056419) (lf 2056419))) (node (node (lf 9731956877) (lf 1144026464464650316) (lf 9731956877) (lf 9731956877)) (node (lf 103915996881045) (lf 1144031961552732246) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 104463134605326) (lf 118211661586583) (lf 118211661586583)) (lf 1711436586065756268)) (node (node (lf 6107389979) (lf 783720896249823260) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 124809469149206) (lf 516155) (lf 516155)) (node (lf 122060556337312) (lf 855787293360242710) (lf 122060556337312) (lf 122060556337312)) (lf 3522863)) (node (node (lf 15503515811) (lf 139646433181724) (lf 15503515811) (lf 15503515811)) (node (lf 15638012101) (lf 16845766704) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 999906880153747488) (lf 1663147) (lf 1663147)) (lf 3359083)))) (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 15637749925) (lf 7896134299634698403884) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140365) (lf 1044959921273897028) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735087) (lf 107763145932836) (lf 8523735087) (lf 8523735087))) (node (node (lf 9597722763) (lf 1135002771930857477) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 9150548933142830039098) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712329) (lf 108861046964236) (lf 1712329) (lf 1712329)) (lf 8523817079)) (node (node (lf 14161207443) (lf 1135024762902249558) (lf 14161207443) (lf 14161207443)) (node (lf 16577257623) (lf 1022399588180606988) (lf 16577257623) (lf 16577257623)) (node (lf 16711885015) (lf 846764700808249364) (lf 16711885015) (lf 16711885015)) (lf 3547567)) (node (node (lf 10478164982626875768844) (lf 1144009971319816220) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 175926021652512) (lf 16845586458) (lf 175926021652512) (lf 175926021652512)) (node (lf 108203214782563297027211302) (lf 999887088541499418) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342661))) (node (node (node (lf 1597603) (lf 98965106622492) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 9298276000423524368428) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 1044959922884509788) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906513073) (lf 108863462883376) (lf 15906513073) (lf 15906513073))) (node (node (lf 81000834017453136196747268) (lf 1116991672695062580) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879702673) (lf 9371909871923351961676) (lf 11879702673) (lf 11879702673)) (node (lf 14832836805) (lf 7305586271203111387150) (lf 14832836805) (lf 14832836805)) (lf 2039929)) (node (node (lf 14429642899) (lf 126450683117573) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 720654013959503886) (lf 16711622809) (lf 16711622809)) (node (lf 12765696388194831515674) (lf 8117423157731438084116) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178773)) (node (node (lf 270353) (lf 1035930175722176540) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 16845635616) (lf 1630279) (lf 1630279)) (node (lf 13282196222757233557544) (lf 114359544709146) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3424599))) (node (node (node (lf 1237127) (lf 136347495137285) (lf 1237127) (lf 1237127)) (node (lf 103915728511117) (lf 9371909855430677545006) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858267791) (lf 999880490532110348) (lf 114912858267791) (lf 114912858267791)) (node (lf 811059) (lf 882809993186279486) (lf 811059) (lf 811059))) (node (node (lf 927837190347636870) (lf 963882476215304197) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12550824083) (lf 113256409284686) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 846766899428884494) (lf 48934106488855) (lf 48934106488855)) (lf 1121531562716496056)) (node (node (lf 14563877015) (lf 1144040758115811430) (lf 14563877015) (lf 14563877015)) (node (lf 9224218816401005428890) (lf 1022425976996937748) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14967087313) (lf 846764700942467094) (lf 14967087313) (lf 14967087313)) (lf 3195173)) (node (node (lf 6641602578041397330052) (lf 1117005965339246620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 1044959919260631078) (lf 5436416069) (lf 5436416069)) (node (lf 1941731) (lf 936852087324147744) (lf 1941731) (lf 1941731)) (lf 3375461))) (node (node (node (lf 1187973) (lf 1035922481221517356) (lf 1187973) (lf 1187973)) (node (lf 91276186993368266130636814) (lf 9371909858729212428340) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1513254010252525640) (lf 87970325725196) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1859763) (lf 127556100358206) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 113258623959118) (lf 10805715085) (lf 10805715085)) (node (lf 9002839869819446395028) (lf 138546787418202) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 114358739402766) (lf 135804116066455) (lf 135804116066455)) (lf 1139548161054703836)) (node (node (lf 12483518602) (lf 927836086473162780) (lf 12483518602) (lf 12483518602)) (node (lf 1040447) (lf 16845553686) (lf 1040447) (lf 1040447)) (node (lf 843875) (lf 999903580947726358) (lf 843875) (lf 843875)) (lf 3473717)) (node (node (lf 2751782949) (lf 1117019159478976540) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 1022435875017654328) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 999913477223612448) (lf 7315693645) (lf 7315693645)) (lf 3539307)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 963864884297777196) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 15235334214) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958095) (lf 12617826342) (lf 1958095) (lf 1958095))) (node (node (lf 10403045515) (lf 1144009971924451374) (lf 10403045515) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 9298194943326812946490) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107586579) (lf 999920072951300108) (lf 6107586579) (lf 6107586579)) (lf 8523800663)) (node (node (lf 1220629) (lf 9060515930) (lf 1220629) (lf 1220629)) (node (lf 1107986675349635222) (lf 1022418279878557708) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136903762043033) (lf 87970862596116) (lf 136903762043033) (lf 136903762043033)) (lf 3227913)) (node (node (lf 2214780943) (lf 963869282075574300) (lf 2214780943) (lf 2214780943)) (node (lf 4765294659) (lf 1022418281220735008) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 91269800181786) (lf 135805189808295) (lf 135805189808295)) (lf 3539277))) (node (node (node (lf 172037) (lf 112159112134684) (lf 172037) (lf 172037)) (node (lf 26941055082509) (lf 9150395804158429397038) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 1859806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071986469257216176) (lf 120958090969136) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 7527046280383705464964) (lf 1144013270325116980) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 1035940071327170636) (lf 1466419) (lf 1466419)) (node (lf 14564237461) (lf 5903651735997144842254) (lf 14564237461) (lf 14564237461)) (lf 13872496543863466033208)) (node (node (lf 2214797335) (lf 136347495727111) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 1022425976594284558) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 999913476418306068) (lf 68725718605853) (lf 68725718605853)) (lf 3293461)) (node (node (lf 2617548835) (lf 927853678659469340) (lf 2617548835) (lf 2617548835)) (node (lf 118211393167559) (lf 138001327095844) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712016073) (lf 14899429402) (lf 16712016073) (lf 16712016073)) (lf 3227993))) (node (node (node (lf 335879) (lf 139646903238684) (lf 335879) (lf 335879)) (node (lf 6936768500368374268044) (lf 1144009971320258606) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609439695047) (lf 999881590043754508) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056437) (lf 13154877508) (lf 2056437) (lf 2056437))) (node (node (lf 3288473615) (lf 112156897542149) (lf 3288473615) (lf 3288473615)) (node (lf 11363716797751741530148) (lf 1144027563506221134) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122610110882003) (lf 999895883829346318) (lf 122610110882003) (lf 122610110882003)) (lf 1040507)) (node (node (lf 12416458905) (lf 1135043454465704056) (lf 12416458905) (lf 12416458905)) (node (lf 139100906021037) (lf 1044959918052671508) (lf 139100906021037) (lf 139100906021037)) (node (lf 14966988961) (lf 999887088273063958) (lf 14966988961) (lf 14966988961)) (lf 3227943)) (node (node (lf 1368103) (lf 1035945568885194780) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 1022424879364341808) (lf 7047094345) (lf 7047094345)) (node (lf 1958115) (lf 12617777184) (lf 1958115) (lf 1958115)) (lf 3506533))) (node (node (node (lf 1253521) (lf 1144008872412823596) (lf 1253521) (lf 1253521)) (node (lf 91277957943849737030778894) (lf 1144013269855060020) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1513254010252492816) (lf 90169349013516) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8389599349) (lf 14899773508) (lf 8389599349) (lf 8389599349))) (node (node (lf 14027071633) (lf 1135020364855738446) (lf 14027071633) (lf 14027071633)) (node (lf 12416606375) (lf 1135043453861691482) (lf 12416606375) (lf 12416606375)) (node (lf 9076770979996205891734) (lf 120955809267726) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2089087)) (node (node (lf 18143888236557) (lf 1135001672419213340) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523341871) (lf 1022418280818081818) (lf 8523341871) (lf 8523341871)) (node (lf 57731139018789) (lf 999913476552523798) (lf 57731139018789) (lf 57731139018789)) (lf 3391803)) (node (node (lf 3288670245) (lf 1144050653250650140) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 124807321976894) (lf 13893214411) (lf 13893214411)) (node (lf 7315497005) (lf 120957017227296) (lf 7315497005) (lf 7315497005)) (lf 3424627)))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 94564711612460) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 1044959922079203408) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 127554489745446) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 963869285229969460) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 927853679464792140) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 5903624714399380570126) (lf 14430134467) (lf 14430134467)) (lf 16712130775)) (node (node (lf 10182836929063844724740) (lf 136348368306266) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825639465) (lf 1022438071088152588) (lf 3825639465) (lf 3825639465)) (node (lf 16711885001) (lf 96766955749396) (lf 16711885001) (lf 16711885001)) (lf 3178765)) (node (node (lf 4228079639) (lf 1116991671687872540) (lf 4228079639) (lf 4228079639)) (node (lf 13624729795) (lf 1022424878290599968) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 855787293628678170) (lf 1908841) (lf 1908841)) (lf 3490127))) (node (node (node (lf 1220741) (lf 117653515763717) (lf 1220741) (lf 1220741)) (node (lf 11068532857727317475340) (lf 9371783754641110941742) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 43435743043599) (lf 5460875833932270125068) (lf 43435743043599) (lf 43435743043599)) (node (lf 974965) (lf 12617973816) (lf 974965) (lf 974965))) (node (node (lf 5301739535) (lf 102263507681338) (lf 5301739535) (lf 5301739535)) (node (lf 1482931) (lf 9372062994310682837068) (lf 1482931) (lf 1482931)) (node (lf 16443285653) (lf 999883789201260558) (lf 16443285653) (lf 16443285653)) (lf 136905775325369)) (node (node (lf 3825410069) (lf 139646903238756) (lf 3825410069) (lf 3825410069)) (node (lf 11585104749883086422042) (lf 16845488142) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2072797) (lf 127553281785876) (lf 2072797) (lf 2072797)) (lf 3473693)) (node (node (lf 55528357404707) (lf 1035940071326973980) (lf 55528357404707) (lf 55528357404707)) (node (lf 8486466154191170060422) (lf 1044959919126413348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 7010501426313609642016) (lf 893003) (lf 893003)) (lf 3391835))) (node (node (node (lf 598033) (lf 837764097616855084) (lf 598033) (lf 598033)) (node (lf 8707709974640019669132) (lf 9372080992216517935150) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405532684431) (lf 7010456379322219577356) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056439) (lf 14765490268) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 1035940073407561804) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995733) (lf 9298276019115222040654) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610110881943) (lf 122058408312846) (lf 122610110881943) (lf 122610110881943)) (lf 2089211)) (node (node (lf 3959660571) (lf 1144052852273938437) (lf 3959660571) (lf 3959660571)) (node (lf 138551150198956) (lf 1022405086409916438) (lf 138551150198956) (lf 138551150198956)) (node (lf 14564335777) (lf 999895884366217238) (lf 14564335777) (lf 14564335777)) (lf 3457325)) (node (node (lf 10847144907794660253702) (lf 6711623708) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14564270279) (lf 124809469362224) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 8560145022098342395936) (lf 1859787) (lf 1859787)) (lf 3457383))) (node (node (node (lf 1646745) (lf 927837189676056622) (lf 1646745) (lf 1646745)) (node (lf 97318524477583) (lf 9371981916323250487348) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448521) (lf 990895281510514700) (lf 14027448521) (lf 14027448521)) (node (lf 8389566517) (lf 14899789894) (lf 8389566517) (lf 8389566517))) (node (node (lf 1543675923) (lf 117656804606038) (lf 1543675923) (lf 1543675923)) (node (lf 16577454265) (lf 1144040757645852772) (lf 16577454265) (lf 16577454265)) (node (lf 66526426882121) (lf 6789077440436839301140) (lf 66526426882121) (lf 66526426882121)) (lf 1720444884832075838)) (node (node (lf 51129237069837) (lf 918829986595848220) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325167) (lf 1022425977399590938) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280612) (lf 120956346138646) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522875)) (node (node (lf 7046832169) (lf 9150395803058917769260) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 124809066807384) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 846773497975144484) (lf 16980484301) (lf 16980484301)) (lf 3408249))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (node (lf 15637749927) (lf 918828888023990316) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 1044959920871243838) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927759) (lf 122058408493092) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812045835) (lf 1035923580733145134) (lf 1812045835) (lf 1812045835)) (node (lf 96218744414351) (lf 918836585276473402) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712333) (lf 8560145011103226118156) (lf 1712333) (lf 1712333)) (node (lf 2072821) (lf 14899937368) (lf 2072821) (lf 2072821))) (node (node (lf 14161191059) (lf 1117010364258517078) (lf 14161191059) (lf 14161191059)) (node (lf 12013854871) (lf 9372081023002843512934) (lf 12013854871) (lf 12013854871)) (node (lf 1549304248486395928) (lf 7010456383720266088468) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3162371)) (node (node (lf 10478164982626875818004) (lf 1035923578652311580) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 3825606689) (lf 138003608715290) (lf 3825606689) (lf 3825606689)) (node (lf 108203214782563847118798918) (lf 7231844337501482516506) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3547567))) (node (node (node (lf 1597579) (lf 138547391594503) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 1135001672419672108) (lf 12550791339) (lf 12550791339)) (node (lf 121509793800333) (lf 15235481688) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040730801) (lf 104465416306736) (lf 16040730801) (lf 16040730801))) (node (node (lf 80999653353768227677749252) (lf 1035926879268028468) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215841098488869093392) (lf 963882477154910284) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832787653) (lf 5682272792713718054926) (lf 14832787653) (lf 14832787653)) (lf 16577781975)) (node (node (lf 1237015) (lf 139646433181701) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 1022399588314824718) (lf 12416622761) (lf 12416622761)) (node (lf 12765696388745191374874) (lf 122058408362004) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3326221)) (node (node (lf 1288063580033433614) (lf 963872580610506780) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 13758931139) (lf 124809469231136) (lf 13758931139) (lf 13758931139)) (node (lf 66527500738633) (lf 999903581216161818) (lf 66527500738633) (lf 66527500738633)) (lf 3293521))) (node (node (node (lf 319495) (lf 126450682527749) (lf 319495) (lf 319495)) (node (lf 103915728511141) (lf 9298086850338686091310) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609573945547) (lf 846758103201513484) (lf 122609573945547) (lf 122609573945547)) (node (lf 974931) (lf 120958627840056) (lf 974931) (lf 974931))) (node (node (lf 927820697673220230) (lf 1135009369739460666) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1466531) (lf 9150548944137946316878) (lf 1466531) (lf 1466531)) (node (lf 1098999269451923604) (lf 8117288046444081840142) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 1121531563521933496)) (node (node (lf 10268893333) (lf 1135033558861054054) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029098) (lf 1022418280415428628) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202699579599) (lf 999883789738131478) (lf 140202699579599) (lf 140202699579599)) (lf 3490079)) (node (node (lf 88255274378863047984037892) (lf 113255738097692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 1022425978204897318) (lf 5436416071) (lf 5436416071)) (node (lf 614443) (lf 101165807632416) (lf 614443) (lf 614443)) (lf 3195229))) (node (node (node (lf 1253511) (lf 94566926286892) (lf 1253511) (lf 1253511)) (node (lf 34637904994319) (lf 9150512901047276126260) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125265038) (lf 7010483400919983849484) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056403) (lf 999913479236878398) (lf 2056403) (lf 2056403))) (node (node (lf 10805715087) (lf 963883578881130574) (lf 10805715087) (lf 10805715087)) (node (lf 6936804533563976614036) (lf 9371981935014948159574) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068487) (lf 107761669537806) (lf 135804653068487) (lf 135804653068487)) (lf 1711436586065756252)) (node (node (lf 102264984453258) (lf 810742494416699420) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341883) (lf 138003608682518) (lf 8523341883) (lf 8523341883)) (node (lf 122060287901856) (lf 122058408378390) (lf 122060287901856) (lf 122060287901856)) (lf 3309873)) (node (node (lf 15503581351) (lf 136347495727132) (lf 15503581351) (lf 15503581351)) (node (lf 14564335817) (lf 124807187726392) (lf 14564335817) (lf 14564335817)) (node (lf 9224444023323630321834) (lf 107762877497376) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391851)))) (node (node (node (node (lf 548875) (lf 3473789) (lf 548875) (lf 548875)) (node (lf 12416589993) (lf 927836087949836332) (lf 12416589993) (lf 12416589993)) (node (lf 51132458639373) (lf 15235317828) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 127554355527716) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 1135002772535476270) (lf 10403029131) (lf 10403029131)) (node (lf 131404458745999) (lf 1035930175722438714) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712273) (lf 8560226075896518934540) (lf 1712273) (lf 1712273)) (lf 8121147495)) (node (node (lf 12013756563) (lf 1144031962022789206) (lf 12013756563) (lf 12013756563)) (node (lf 855785096216887446) (lf 1022401787203895308) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14564384921) (lf 7010483405318030360596) (lf 14564384921) (lf 14564384921)) (lf 3383707)) (node (node (lf 2214813719) (lf 837768490630152220) (lf 2214813719) (lf 2214813719)) (node (lf 175926021586976) (lf 1022407286104293408) (lf 175926021586976) (lf 175926021586976)) (node (lf 131407277777063) (lf 87971265249306) (lf 131407277777063) (lf 131407277777063)) (lf 3211591))) (node (node (node (lf 7158066364012550996100) (lf 102258473926661) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 9372062976718496792620) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8117504253868195217548) (lf 15235514460) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638077617) (lf 999913478297354288) (lf 15638077617) (lf 15638077617))) (node (node (lf 112711552835723) (lf 1135006070465789957) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879686313) (lf 1117004865827717196) (lf 11879686313) (lf 11879686313)) (node (lf 16443482329) (lf 8117243010447808053262) (lf 16443482329) (lf 16443482329)) (lf 66527500640313)) (node (node (lf 963853893275631750) (lf 126452763508836) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 136901614280873) (lf 1022407284896333838) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810525) (lf 8560145015501272629268) (lf 1810525) (lf 1810525)) (lf 3195157)) (node (node (lf 2214830105) (lf 1116994970222805020) (lf 2214830105) (lf 2214830105)) (node (lf 47834058006599) (lf 1022408385884373028) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016103) (lf 118757591285786) (lf 16712016103) (lf 16712016103)) (lf 3490135))) (node (node (node (lf 1368199) (lf 136348368306204) (lf 1368199) (lf 1368199)) (node (lf 130304812916909) (lf 1116988373153300526) (lf 130304812916909) (lf 130304812916909)) (node (lf 131406606508239) (lf 81373255860236) (lf 131406606508239) (lf 131406606508239)) (node (lf 679987) (lf 122058542907454) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 963882479369502796) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 1035941170838716494) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713788998) (lf 90169483231246) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1121530463204868280)) (node (node (lf 10805780629) (lf 1144040757645852679) (lf 10805780629) (lf 10805780629)) (node (lf 9224227823600260169882) (lf 1022431474555158548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967087265) (lf 7010483406417541988374) (lf 14967087265) (lf 14967087265)) (lf 3260709)) (node (node (lf 774711505958748292) (lf 1135020364117164060) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5973286981) (lf 15235072038) (lf 5973286981) (lf 5973286981)) (node (lf 2056429) (lf 972880884343177248) (lf 2056429) (lf 2056429)) (lf 3391845))) (node (node (node (lf 1253509) (lf 1135001672419213317) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169894) (lf 1035926877187555380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396576851988690042896) (lf 846766899294666764) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 7674737355146901635140) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 1035941172919189582) (lf 11879456909) (lf 11879456909)) (node (lf 9002857884217955877012) (lf 139646433263706) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 999917874062229518) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1139548161054703804)) (node (node (lf 102264984453258) (lf 94564040146972) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228341807) (lf 1022405086678351898) (lf 4228341807) (lf 4228341807)) (node (lf 1892579) (lf 104463671476246) (lf 1892579) (lf 1892579)) (lf 3309881)) (node (node (lf 3288670247) (lf 1135033558256893980) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 1044959920468590648) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 114359947362336) (lf 7315693613) (lf 7315693613)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 963864884968865836) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082829) (lf 16845946950) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958063) (lf 104464745218086) (lf 1958063) (lf 1958063))) (node (node (lf 11476787339) (lf 837768495663366196) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 9298276008120105762874) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761491) (lf 120955675049996) (lf 1761491) (lf 1761491)) (lf 7986798679)) (node (node (lf 29139004497941) (lf 126450683035653) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974287171734) (lf 124807187365900) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1777865) (lf 7010501419716539875348) (lf 1777865) (lf 1777865)) (lf 3260681)) (node (node (lf 4228128791) (lf 98962086723612) (lf 4228128791) (lf 4228128791)) (node (lf 13356277955) (lf 124807187529760) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 999895884634652698) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359055))) (node (node (node (lf 303109) (lf 112159246352412) (lf 303109) (lf 303109)) (node (lf 59926403915789) (lf 9297969756748374245422) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898083468) (lf 2056414) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130857723101360) (lf 14899609648) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 918828891447050372) (lf 1144013270459334708) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959857203) (lf 1117004865827799116) (lf 3959857203) (lf 3959857203)) (node (lf 16443449493) (lf 7010456380421731205134) (lf 16443449493) (lf 16443449493)) (lf 13872496542763149099064)) (node (node (lf 3825410071) (lf 138546787418117) (lf 3825410071) (lf 3825410071)) (node (lf 11585104751532957909034) (lf 1022431474152505358) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 68725718491165) (lf 999920073488171028) (lf 68725718491165) (lf 68725718491165)) (lf 3326229)) (node (node (lf 11208532131) (lf 963882476215304220) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 1022424878559035428) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016041) (lf 127553684439066) (lf 16712016041) (lf 16712016041)) (lf 3277145))) (node (node (node (lf 598023) (lf 139647037456412) (lf 598023) (lf 598023)) (node (lf 8707709976289488486564) (lf 9371981913024715604014) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 113813078204559) (lf 82472767504396) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007267) (lf 13289095238) (lf 2007267) (lf 2007267))) (node (node (lf 5435957263) (lf 112159112331340) (lf 5435957263) (lf 5435957263)) (node (lf 11363716797751741530132) (lf 1117005965339426894) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 119311441748119) (lf 96766553096206) (lf 119311441748119) (lf 119311441748119)) (lf 1007707)) (node (node (lf 14563942553) (lf 1144050653720461432) (lf 14563942553) (lf 14563942553)) (node (lf 103916332548268) (lf 15234924564) (lf 103916332548268) (lf 103916332548268)) (node (lf 14832836817) (lf 87970996813846) (lf 14832836817) (lf 14832836817)) (lf 3309863)) (node (node (lf 56628003282983) (lf 1117010363385823260) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047159881) (lf 1022425978875985968) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 7231979448788838760480) (lf 2056431) (lf 2056431)) (lf 3359079))) (node (node (node (lf 1384593) (lf 810743599364210734) (lf 1384593) (lf 1384593)) (node (lf 97318524510375) (lf 1116991671688265780) (lf 97318524510375) (lf 97318524510375)) (node (lf 1513254010118275088) (lf 96766418878476) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8121131109) (lf 127556503011396) (lf 8121131109) (lf 8121131109))) (node (node (lf 14027202705) (lf 1144027563976278094) (lf 14027202705) (lf 14027202705)) (node (lf 12416606359) (lf 1144050653250650202) (lf 12416606359) (lf 12416606359)) (node (lf 9076798002144061472918) (lf 14899331086) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1720444884832141422)) (node (node (lf 51129505521691) (lf 1144008871808172060) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819325103) (lf 124807187480602) (lf 12819325103) (lf 12819325103)) (node (lf 59930162274341) (lf 114359276273686) (lf 59930162274341) (lf 59930162274341)) (lf 3440955)) (node (node (lf 3825541157) (lf 1144052852273938460) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 124807724630084) (lf 13758980291) (lf 13758980291)) (node (lf 2072813) (lf 14899478560) (lf 2072813) (lf 2072813)) (lf 3539315)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 11611234467) (lf 1116987273641672748) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323589) (lf 16846028880) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718415) (lf 999900284157624368) (lf 17114718415) (lf 17114718415))) (node (node (lf 7453250302387237781643) (lf 98964972716084) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719405) (lf 9150512914241415659596) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 846758103335731214) (lf 14430134419) (lf 14430134419)) (lf 2040055)) (node (node (lf 10182836931263069331460) (lf 138546787336197) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8120639541) (lf 124809469067276) (lf 8120639541) (lf 8120639541)) (node (lf 16711884953) (lf 101165002326036) (lf 16711884953) (lf 16711884953)) (lf 3195149)) (node (node (lf 4228079631) (lf 1135006070465789980) (lf 4228079631) (lf 4228079631)) (node (lf 14161600707) (lf 1022425977802244128) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 990895282450038810) (lf 66527500755045) (lf 66527500755045)) (lf 3178833))) (node (node (node (lf 1351813) (lf 117656804573212) (lf 1351813) (lf 1351813)) (node (lf 97318390292645) (lf 7896125293534955274286) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920481182758551622) (lf 5903597691702104670220) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958563) (lf 999903583229427768) (lf 958563) (lf 958563))) (node (node (lf 43433863536651) (lf 1035930177802911802) (lf 43433863536651) (lf 43433863536651)) (node (lf 12550840499) (lf 9372081008709192351820) (lf 12550840499) (lf 12550840499)) (node (lf 1098999269854691524) (lf 84671925010446) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 136905641238745)) (node (node (lf 5972893717) (lf 139646433263623) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 1022401787740766228) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353229) (lf 5903651740395191353366) (lf 16980353229) (lf 16980353229)) (lf 3490077)) (node (node (lf 55528357437477) (lf 1117004865827602460) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489772093574) (lf 15235055652) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 892971) (lf 90170691190816) (lf 892971) (lf 892971)) (lf 3440987))) (node (node (node (lf 598057) (lf 918828890909671468) (lf 598057) (lf 598057)) (node (lf 8707709976289488437388) (lf 9150422829054728552500) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131406606491791) (lf 8117261023746805940236) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023651) (lf 1818812) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 1117004866700378188) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447589) (lf 9372062995410194464846) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 12617629710) (lf 119311441649815) (lf 119311441649815)) (lf 2056379)) (node (node (lf 6107144219) (lf 1144052852743716988) (lf 6107144219) (lf 6107144219)) (node (lf 138551150149804) (lf 124807187447830) (lf 138551150149804) (lf 138551150149804)) (node (lf 122060556402896) (lf 96767089967126) (lf 122060556402896) (lf 122060556402896)) (lf 3522861)) (node (node (lf 11745435815) (lf 126450683035676) (lf 11745435815) (lf 11745435815)) (node (lf 15638012103) (lf 1044959919931719728) (lf 15638012103) (lf 15638012103)) (node (lf 1859755) (lf 104464342564896) (lf 1859755) (lf 1859755)) (lf 3506535))) (node (node (node (lf 1646761) (lf 963865986695086126) (lf 1646761) (lf 1646761)) (node (lf 131403519221927) (lf 9298276004821570879540) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712335) (lf 122058408296460) (lf 1712335) (lf 1712335)) (node (lf 7852564533) (lf 127556637229126) (lf 7852564533) (lf 7852564533))) (node (node (lf 1812111379) (lf 117654455762949) (lf 1812111379) (lf 1812111379)) (node (lf 12416508055) (lf 1144050653250650212) (lf 12416508055) (lf 12416508055)) (node (lf 66526426882073) (lf 7969669061156398088212) (lf 66526426882073) (lf 66526426882073)) (lf 14093884496544902529086)) (node (node (lf 18143888187405) (lf 927837185984806940) (lf 18143888187405) (lf 18143888187405)) (node (lf 139650796044462) (lf 1022431474957811738) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678058756990325784612) (lf 1044957169407819798) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3350935)) (node (node (lf 7046897705) (lf 9371756731943835041836) (lf 7046897705) (lf 7046897705)) (node (lf 927853687049044106) (lf 15235530940) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16980484269) (lf 7010555471708161441828) (lf 16980484269) (lf 16980484269)) (lf 3424633))))) (node (node (node (node (node (lf 155655) (lf 3391869) (lf 155655) (lf 155655)) (node (lf 11879653541) (lf 9150503889449974857772) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140421) (lf 15235268670) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927727) (lf 12617809956) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812062219) (lf 1116988374025961518) (lf 1812062219) (lf 1812062219)) (node (lf 105015105904783) (lf 8486421110491804434490) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432081) (lf 104463000387596) (lf 14027432081) (lf 14027432081)) (node (lf 2007221) (lf 14899970140) (lf 2007221) (lf 2007221))) (node (node (lf 10403111059) (lf 1135024762163740677) (lf 10403111059) (lf 10403111059)) (node (lf 12819161239) (lf 9372081032898448162936) (lf 12819161239) (lf 12819161239)) (node (lf 1777879) (lf 8117261028144852451348) (lf 1777879) (lf 1777879)) (lf 3416479)) (node (node (lf 10478164982626875817996) (lf 1116988373152940060) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1441185969377509408) (lf 1044959918455324698) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 108203214782563847118798886) (lf 7674566195271317061658) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195205))) (node (node (node (lf 1335443) (lf 95666437472284) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 1144008871808630828) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 16846094424) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906709713) (lf 107763951239216) (lf 15906709713) (lf 15906709713))) (node (node (lf 81000833945388945089052676) (lf 1116991672560844852) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702701) (lf 9150548943038434689100) (lf 11879702701) (lf 11879702701)) (node (lf 14832787605) (lf 5903633721598635327502) (lf 14832787605) (lf 14832787605)) (lf 2023655)) (node (node (lf 10256777027746147745798) (lf 139646903238746) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622837) (lf 1022401787338113038) (lf 16711622837) (lf 16711622837)) (node (lf 12765696388745191309338) (lf 12617678868) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3162383)) (node (node (lf 1318945) (lf 102260621656092) (lf 1318945) (lf 1318945)) (node (lf 13758963909) (lf 1044959918857977888) (lf 13758963909) (lf 13758963909)) (node (lf 66527500738601) (lf 104463939911706) (lf 66527500738601) (lf 66527500738601)) (lf 3342673))) (node (node (node (lf 581639) (lf 126452763508764) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 9371873826633658515502) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300559) (lf 7010429357724455305228) (lf 114912858300559) (lf 114912858300559)) (node (lf 974899) (lf 14899675192) (lf 974899) (lf 974899))) (node (node (lf 7600842263877932630150) (lf 1144016568860000314) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466515) (lf 9298122896727891165262) (lf 1466515) (lf 1466515)) (node (lf 1098999269854576788) (lf 999887087736193038) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 1121531563521802424)) (node (node (lf 10805780631) (lf 1135033558995271782) (lf 10805780631) (lf 10805780631)) (node (lf 9224227824150620029082) (lf 124807187431444) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139652943757518) (lf 84672461881366) (lf 139652943757518) (lf 139652943757518)) (lf 3522847)) (node (node (lf 88255274414891845003001860) (lf 113256409186332) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 1022431475763118118) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133264657432618) (lf 855787294031331360) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3318163))) (node (node (node (lf 1384583) (lf 94564711235591) (lf 1384583) (lf 1384583)) (node (lf 25841409253391) (lf 9371873829932193398836) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 7674566187574735667212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056371) (lf 120959030493246) (lf 2056371) (lf 2056371))) (node (node (lf 11879456911) (lf 963883579015348302) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759972) (lf 9298276023513268551766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 999907978457432078) (lf 122609976533143) (lf 122609976533143)) (lf 1711436586065690716)) (node (node (lf 10403070090) (lf 837764092583575580) (lf 10403070090) (lf 10403070090)) (node (lf 516143) (lf 1044959918186889238) (lf 516143) (lf 516143)) (node (lf 120960776274080) (lf 12617695254) (lf 120960776274080) (lf 120960776274080)) (lf 3375413)) (node (node (lf 8486285992611741450374) (lf 138546787418140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 1022424879901212728) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 108862389141536) (lf 1941613) (lf 1941613)) (lf 3457387)))) (node (node (node (node (lf 548883) (lf 3506557) (lf 548883) (lf 548883)) (node (lf 15637815465) (lf 9298086849239174463532) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947140) (lf 16845930564) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958119) (lf 96768163708966) (lf 1958119) (lf 1958119))) (node (node (lf 11476770955) (lf 1135002772669693998) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 1135009369000984634) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 114358605185036) (lf 1728595) (lf 1728595)) (lf 8121147479)) (node (node (lf 14161240211) (lf 6711623685) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974287270054) (lf 1022405085738827788) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16711885015) (lf 7969714097152671875092) (lf 16711885015) (lf 16711885015)) (lf 3178761)) (node (node (lf 2214813711) (lf 918833285130780700) (lf 2214813711) (lf 2214813711)) (node (lf 175925618933792) (lf 1022408385615937568) (lf 175925618933792) (lf 175925618933792)) (node (lf 128108608413863) (lf 846766900234190874) (lf 128108608413863) (lf 128108608413863)) (lf 3375437))) (node (node (node (lf 1089541) (lf 102263507337244) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 9372080991117006307372) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 16846127196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130857723298000) (lf 114361021104176) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 774698310208405636) (lf 1135006071070359604) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686289) (lf 1135019264605634636) (lf 11879686289) (lf 11879686289)) (node (lf 14832836757) (lf 999881590177972238) (lf 14832836757) (lf 14832836757)) (lf 13872496543863466164312)) (node (node (lf 1253401) (lf 136347495727109) (lf 1253401) (lf 1253401)) (node (lf 136901614280857) (lf 1022418280012775438) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725718605901) (lf 104463537258516) (lf 68725718605901) (lf 68725718605901)) (lf 3227925)) (node (node (lf 10805772432) (lf 1135009369000722460) (lf 10805772432) (lf 10805772432)) (node (lf 56630687948871) (lf 1022413883442593828) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257865) (lf 999920073890824218) (lf 15638257865) (lf 15638257865)) (lf 3178841))) (node (node (node (lf 1630343) (lf 138547391594524) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 1135002771931217966) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609573945487) (lf 5903633720499123699724) (lf 122609573945487) (lf 122609573945487)) (node (lf 111830139851395718072385586) (lf 1044939579771912254) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1140973581) (lf 963882479503720524) (lf 1140973581) (lf 1140973581)) (node (lf 29140480991253) (lf 1117005965339344974) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104419557713788950) (lf 999890386271125518) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2056315)) (node (node (lf 12416393365) (lf 1144040758250029158) (lf 12416393365) (lf 12416393365)) (node (lf 103916399665325) (lf 1022438071625023508) (lf 103916399665325) (lf 103916399665325)) (node (lf 14967054545) (lf 7969714098252183502870) (lf 14967054545) (lf 14967054545)) (lf 3309861)) (node (node (lf 810740302977712260) (lf 1144027563506122780) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047028805) (lf 16845684774) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 990895282852692000) (lf 1941707) (lf 1941707)) (lf 3424613))) (node (node (node (lf 1384581) (lf 1135001673023848492) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169870) (lf 1116991671688183860) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396576851988690042896) (lf 7010501415318493364236) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056518695862450) (lf 114362363281476) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940557) (lf 1135020364117164037) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424645268) (lf 1117019159478976602) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 118756785979406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1139548161054572732)) (node (node (lf 102264984453258) (lf 94564711235612) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705583) (lf 1022407285701640218) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 999906879482658838) (lf 1859779) (lf 1859779)) (lf 3326265)) (node (node (lf 3825541159) (lf 1144040757645852700) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 15235219512) (lf 6107537483) (lf 6107537483)) (node (lf 8389501005) (lf 118757993938976) (lf 8389501005) (lf 8389501005)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 3959791659) (lf 8486466138791496826924) (lf 3959791659) (lf 3959791659)) (node (lf 112713566560397) (lf 1022435876628267088) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 999907980068044838) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624270987) (lf 918833288956182580) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 9372080998813587701818) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728707) (lf 14899314700) (lf 1728707) (lf 1728707)) (lf 17114800375)) (node (node (lf 83417800140907063963435012) (lf 126452763508826) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107989973884518550) (lf 1022421578413490188) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 2040025) (lf 90169885884436) (lf 2040025) (lf 2040025)) (lf 3293449)) (node (node (lf 4228128783) (lf 98962757812252) (lf 4228128783) (lf 4228128783)) (node (lf 13624713411) (lf 1022421579755667488) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 96767358402586) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440975))) (node (node (node (lf 565253) (lf 113254932381701) (lf 565253) (lf 565253)) (node (lf 11068532859376786292772) (lf 9371756733043346669614) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695823) (lf 15571116136) (lf 1695823) (lf 1695823)) (node (lf 130857454665904) (lf 127555160834096) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 918828891648401540) (lf 918836587491065914) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3959840803) (lf 1144026463994675276) (lf 3959840803) (lf 3959840803)) (node (lf 16443482309) (lf 7305604285601620901902) (lf 16443482309) (lf 16443482309)) (lf 136905775456473)) (node (node (lf 5972893719) (lf 138547391594596) (lf 5972893719) (lf 5972893719)) (node (lf 11585104751532957909018) (lf 1044959917650018318) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1567303803656044572) (lf 120956211920916) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 3162391)) (node (node (lf 11476967587) (lf 112156226453532) (lf 11476967587) (lf 11476967587)) (node (lf 7896134315035445444742) (lf 1022431475628900388) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129196200) (lf 6493992592248802672672) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3342681))) (node (node (node (lf 204817) (lf 783720902088310828) (lf 204817) (lf 204817)) (node (lf 8707655931444491223180) (lf 9298276001523035996206) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609439694991) (lf 5903651734897633214476) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007251) (lf 13960183888) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 112156897542151) (lf 2214731789) (lf 2214731789)) (node (lf 11363716797751741415444) (lf 1144027563506303054) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 122610110881991) (lf 999900281875922958) (lf 122610110881991) (lf 122610110881991)) (lf 1007675)) (node (node (lf 14564139161) (lf 1144050653250650119) (lf 14564139161) (lf 14564139161)) (node (lf 1135011022429913260) (lf 16845537300) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14832836769) (lf 999889287296352278) (lf 14832836769) (lf 14832836769)) (lf 3375405)) (node (node (lf 10846892702916925472774) (lf 1135024762163740700) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13490512069) (lf 1022431476434206768) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 8117423164328507850784) (lf 1958091) (lf 1958091)) (lf 3408231))) (node (node (node (lf 1646737) (lf 837765197128482862) (lf 1646737) (lf 1646737)) (node (lf 97318524510351) (lf 1144013269855141940) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448525) (lf 101164465455116) (lf 14027448525) (lf 14027448525)) (node (lf 8121131061) (lf 999913479773749318) (lf 8121131061) (lf 8121131061))) (node (node (lf 7674638256168252850316) (lf 1144027563506122759) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819308711) (lf 1144052852273938522) (lf 12819308711) (lf 12819308711)) (node (lf 9076798001593970114710) (lf 127552879132686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14093884496544902529086)) (node (node (lf 15944730714125) (lf 810743593928343580) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325179) (lf 138001327013914) (lf 17114325179) (lf 17114325179)) (node (lf 64328208785445) (lf 118757322850326) (lf 64328208785445) (lf 64328208785445)) (lf 3473723)) (node (node (lf 7046766629) (lf 783720899873718316) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 124807858847814) (lf 13758980235) (lf 13758980235)) (node (lf 1941709) (lf 127554087092256) (lf 1941709) (lf 1941709)) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 1135001672419590188) (lf 12550774955) (lf 12550774955)) (node (lf 114912724033677) (lf 1022438076188426328) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 101166881374256) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 98964972798004) (lf 1155085) (lf 1155085)) (node (lf 3288719401) (lf 9298086866831360507980) (lf 3288719401) (lf 3288719401)) (node (lf 14832836819) (lf 8117234003248553295886) (lf 14832836819) (lf 14832836819)) (lf 17114783975)) (node (node (lf 12147925139) (lf 138547391594586) (lf 12147925139) (lf 12147925139)) (node (lf 8120639529) (lf 1044959917515800588) (lf 8120639529) (lf 8120639529)) (node (lf 16711885001) (lf 855787293226024980) (lf 16711885001) (lf 16711885001)) (lf 3244301)) (node (node (lf 4228046863) (lf 1144013269854748700) (lf 4228046863) (lf 4228046863)) (node (lf 1613893) (lf 1022431475360464928) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 122058408411162) (lf 57731273498697) (lf 57731273498697)) (lf 3211601))) (node (node (node (lf 1613957) (lf 8926216220) (lf 1613957) (lf 1613957)) (node (lf 103915728511147) (lf 9371864819434403758126) (lf 103915728511147) (lf 103915728511147)) (node (lf 12322920481182758551566) (lf 7674485122781442850828) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 958547) (lf 104465953177656) (lf 958547) (lf 958547))) (node (node (lf 5301985295) (lf 1035930177937129530) (lf 5301985295) (lf 5301985295)) (node (lf 12148170915) (lf 963883575995449422) (lf 12148170915) (lf 12148170915)) (node (lf 990910679371776148) (lf 6051252710184853962766) (lf 990910679371776148) (lf 990910679371776148)) (lf 136905641238713)) (node (node (lf 3825475609) (lf 139647037456484) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559979) (lf 1022405086275698708) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967038159) (lf 846761402407534614) (lf 14967038159) (lf 14967038159)) (lf 3522845)) (node (node (lf 55528894308389) (lf 1135019264605519900) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 16845668388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909387) (lf 999895885037305888) (lf 909387) (lf 909387)) (lf 3473755))) (node (node (node (lf 79791760605869320014184452) (lf 918828887084204039) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1433647) (lf 9150503893848021368884) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 84671790792716) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023635) (lf 15570796648) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 1135019265209892940) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447573) (lf 9372081009808703979598) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976631495) (lf 8117423154432903200782) (lf 122609976631495) (lf 122609976631495)) (lf 2072701)) (node (node (lf 50031738724379) (lf 1144052852273938439) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 1022425977131155478) (lf 1564735) (lf 1564735)) (node (lf 999920078052524192) (lf 999900282412793878) (lf 999920078052524192) (lf 999920078052524192)) (lf 3359023)) (node (node (lf 15503532199) (lf 136347495645212) (lf 15503532199) (lf 15503532199)) (node (lf 14027399365) (lf 11811971120) (lf 14027399365) (lf 14027399365)) (node (lf 2056395) (lf 7674728328156437577760) (lf 2056395) (lf 2056395)) (lf 3211625))) (node (node (node (lf 7379454317793767374980) (lf 963865986829303854) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155279) (lf 9372062981116543303732) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448465) (lf 12617613324) (lf 14027448465) (lf 14027448465)) (node (lf 16980582645) (lf 999917878491414608) (lf 16980582645) (lf 16980582645))) (node (node (lf 10134659219) (lf 117656670470230) (lf 10134659219) (lf 10134659219)) (node (lf 16577405079) (lf 1144052852273938532) (lf 16577405079) (lf 16577405079)) (node (lf 1549287205854838808) (lf 82473304375316) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 1148555360443678942)) (node (node (lf 51129505521685) (lf 963865983540641820) (lf 51129505521685) (lf 51129505521685)) (node (lf 4228325425) (lf 1022435873004388378) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076771388835266596) (lf 14899396630) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375425)) (node (node (lf 11342766245) (lf 837764094731173932) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 127558584074344) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 96768029491236) (lf 15906480301) (lf 15906480301)) (lf 3449251))))) (node (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 12416524453) (lf 9371864818334892130348) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 16845881406) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 104464611000356) (lf 8523735119) (lf 8523735119))) (node (node (lf 5033287691) (lf 1116988373152940039) (lf 5033287691) (lf 5033287691)) (node (lf 105015105872015) (lf 927843783860142138) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432081) (lf 107761535320076) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 15571075176) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1135024762768031830) (lf 12013723795) (lf 12013723795)) (node (lf 16577454231) (lf 1022398488668962828) (lf 16577454231) (lf 16577454231)) (node (lf 14564384969) (lf 84672327663636) (lf 14564384969) (lf 14564384969)) (lf 3514795)) (node (node (lf 10478164980977407000588) (lf 1135002771930857500) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926021652528) (lf 15234973722) (lf 175926021652528) (lf 175926021652528)) (node (lf 108203214755541699262988326) (lf 7969714100451206758426) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227973))) (node (node (node (lf 1597587) (lf 98964972404764) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 9371981911925203976236) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629901) (lf 124809469722716) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906709681) (lf 999907980739133488) (lf 15906709681) (lf 15906709681))) (node (node (lf 81000834017446539126980612) (lf 1116991671687872519) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702697) (lf 9298122895628379537484) (lf 11879702697) (lf 11879702697)) (node (lf 14161584277) (lf 7010438366023221690382) (lf 14161584277) (lf 14161584277)) (lf 2023639)) (node (node (lf 14429659287) (lf 139646433181703) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 1022405085873045518) (lf 16711622825) (lf 16711622825)) (node (lf 104576584816600607743361050) (lf 7231979442191768993812) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211535)) (node (node (lf 270365) (lf 102261292744732) (lf 270365) (lf 270365)) (node (lf 918844288368394372) (lf 15235022880) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13282128667113555558440) (lf 108861986488346) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359063))) (node (node (node (lf 1171591) (lf 126452897726492) (lf 1171591) (lf 1171591)) (node (lf 130304007577765) (lf 9150548926545760272430) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609573945543) (lf 8117234002149041668108) (lf 122609573945543) (lf 122609573945543)) (node (lf 811091) (lf 127555697705016) (lf 811091) (lf 811091))) (node (node (lf 927837190414786694) (lf 927853682350473292) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550824099) (lf 9371909873022863589454) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 87970459942926) (lf 1761367) (lf 1761367)) (lf 9187586568371679461560)) (node (node (lf 12416393367) (lf 1144040757645852677) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150619963546) (lf 1022421578950361108) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967087321) (lf 6789122477532624715798) (lf 14967087321) (lf 14967087321)) (lf 3178789)) (node (node (lf 99517413531813) (lf 1035941170838618140) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047028807) (lf 1022435873809694758) (lf 7047028807) (lf 7047028807)) (node (lf 1958125) (lf 882808891795603488) (lf 1958125) (lf 1958125)) (lf 3514795))) (node (node (node (lf 1646727) (lf 1035922479140667397) (lf 1646727) (lf 1646727)) (node (lf 34637770711055) (lf 9150548929844295155764) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 999887087601975308) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 14899724350) (lf 1859795) (lf 1859795))) (node (node (lf 14026940559) (lf 113256409186309) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759956) (lf 9372062999808240975958) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068439) (lf 108861181181966) (lf 135804653068439) (lf 135804653068439)) (lf 14020088513050675347548)) (node (node (lf 12483518610) (lf 918828887084204060) (lf 12483518610) (lf 12483518610)) (node (lf 8523341871) (lf 15234940950) (lf 8523341871) (lf 8523341871)) (node (lf 827491) (lf 8117423158830949711894) (lf 827491) (lf 827491)) (lf 3424565)) (node (node (lf 1384489) (lf 139646433263644) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 1022431476971077688) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 7969930276531855818784) (lf 8389501029) (lf 8389501029)) (lf 3506539)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 9371873825534146887724) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114947084) (lf 124809469542470) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2089199) (lf 101166210285606) (lf 2089199) (lf 2089199))) (node (node (lf 13624254603) (lf 1144009971790233646) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 1144016568389943354) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 118756651761676) (lf 6107619411) (lf 6107619411)) (lf 8523800679)) (node (node (lf 7748434236364146507923) (lf 8926298202) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974287270038) (lf 1022413881831981068) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14564384921) (lf 999887088138846228) (lf 14564384921) (lf 14564384921)) (lf 3211529)) (node (node (lf 4228128795) (lf 927840484519739420) (lf 4228128795) (lf 4228128795)) (node (lf 1597507) (lf 1022413883174158368) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 90170288537626) (lf 131407143297191) (lf 131407143297191)) (lf 3457357))) (node (node (node (lf 106501) (lf 112155286536197) (lf 106501) (lf 106501)) (node (lf 24741897609229) (lf 810743596478529582) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 127558584352872) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130857723297968) (lf 118759067680816) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 918813498284261508) (lf 1135006071204577332) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 797232803100295312) (lf 1144026463994593356) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443449541) (lf 82472901722126) (lf 16443449541) (lf 16443449541)) (lf 13872496543863466164280)) (node (node (lf 1677910037) (lf 136348368306276) (lf 1677910037) (lf 1677910037)) (node (lf 1116994424494424216) (lf 124807187382286) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 51133398229021) (lf 999907978860085268) (lf 51133398229021) (lf 51133398229021)) (lf 3277077)) (node (node (lf 1335331) (lf 1144016568389681180) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 124807187562532) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257833) (lf 120956614574106) (lf 15638257833) (lf 15638257833)) (lf 3211609))) (node (node (node (lf 204807) (lf 139646432673797) (lf 204807) (lf 204807)) (node (lf 103915460010125) (lf 1144009971320176686) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967695) (lf 7010438364923710062604) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023669) (lf 12752224318) (lf 2023669) (lf 2023669))) (node (node (lf 2214731791) (lf 112159112249420) (lf 2214731791) (lf 2214731791)) (node (lf 31339638464533) (lf 1135020364117262414) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419007622332438) (lf 91268994875406) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1024123)) (node (node (lf 14563877013) (lf 1135043453861691397) (lf 14563877013) (lf 14563877013)) (node (lf 139100906021045) (lf 124809469132820) (lf 139100906021045) (lf 139100906021045)) (node (lf 14967054497) (lf 8117288050842128351254) (lf 14967054497) (lf 14967054497)) (lf 3162407)) (node (node (lf 810742502202318980) (lf 117653784674332) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5973352521) (lf 124807187660848) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 122058408460320) (lf 1941675) (lf 1941675)) (lf 3457381))) (node (node (node (lf 1646725) (lf 1144008872278605868) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122137102) (lf 1135006070466101300) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513254010252525584) (lf 7231862344203410636812) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2007157) (lf 120959433146436) (lf 2007157) (lf 2007157))) (node (node (lf 11879587985) (lf 1135020364721520718) (lf 11879587985) (lf 11879587985)) (node (lf 12819308723) (lf 1144040757645852762) (lf 12819308723) (lf 12819308723)) (node (lf 9076798002144061571222) (lf 999920073085517838) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9335178535360133824700)) (node (node (lf 18143888236565) (lf 1116987273641295900) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341883) (lf 1022408385213284378) (lf 8523341883) (lf 8523341883)) (node (lf 1859747) (lf 999907978994302998) (lf 1859747) (lf 1859747)) (lf 3359035)) (node (node (lf 7046766631) (lf 1135043453861691420) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 16845832248) (lf 6107553867) (lf 6107553867)) (node (lf 8389500973) (lf 999920074293477408) (lf 8389500973) (lf 8389500973)) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 3959808043) (lf 9371909854331165917228) (lf 3959808043) (lf 3959808043)) (node (lf 121509793849485) (lf 124809469624400) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911055) (lf 999913477626265638) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 927840488210939956) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 7896134317226884448332) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728659) (lf 127552744914956) (lf 1728659) (lf 1728659)) (lf 16712130791)) (node (node (lf 10182728842672787832836) (lf 136347495645189) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1515577) (lf 1022431474018287628) (lf 1515577) (lf 1515577)) (node (lf 1777817) (lf 846773496901402644) (lf 1777817) (lf 1777817)) (lf 3326217)) (node (node (lf 1812127759) (lf 1035926877187244060) (lf 1812127759) (lf 1812127759)) (node (lf 14161584323) (lf 1130507970812559392) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 101165404979226) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457359))) (node (node (node (lf 1155205) (lf 113258757996572) (lf 1155205) (lf 1155205)) (node (lf 11068532859376786292748) (lf 9297996778346138517550) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535523106831) (lf 16846225512) (lf 44535523106831) (lf 44535523106831)) (node (lf 129757943038128) (lf 122058408656952) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 1171471) (lf 963872583764852794) (lf 1171471) (lf 1171471)) (node (lf 3959840787) (lf 9298276018015710412876) (lf 3959840787) (lf 3959840787)) (node (lf 14832672917) (lf 8117261024846317568014) (lf 14832672917) (lf 14832672917)) (lf 136905775456441)) (node (node (lf 2214797333) (lf 139646433263621) (lf 2214797333) (lf 2214797333)) (node (lf 11585104751532957843482) (lf 15234875406) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810637) (lf 14899380244) (lf 1810637) (lf 1810637)) (lf 3375389)) (node (node (lf 1351717) (lf 112156897542172) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 124809469263908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 846766900636844064) (lf 909421) (lf 909421)) (lf 3359067))) (node (node (node (lf 335889) (lf 810742499852582956) (lf 335889) (lf 335889)) (node (lf 8707709976289488486540) (lf 9372062977818008420398) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609439662223) (lf 846761401736445964) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007219) (lf 14497054808) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 1035940071326973957) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740181) (lf 9371981930616901648462) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653084887) (lf 101164599672846) (lf 135804653084887) (lf 135804653084887)) (lf 2072827)) (node (node (lf 1269787) (lf 1144050653854679160) (lf 1269787) (lf 1269787)) (node (lf 138551150198964) (lf 1022401787874983958) (lf 138551150198964) (lf 138551150198964)) (node (lf 14832771233) (lf 999890386807996438) (lf 14832771233) (lf 14832771233)) (lf 3440941)) (node (node (lf 10847144904496058220550) (lf 1144031961552699420) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399367) (lf 1022435874480783408) (lf 14027399367) (lf 14027399367)) (node (lf 1958059) (lf 999903581618815008) (lf 1958059) (lf 1958059)) (lf 3424615))) (node (node (node (lf 1384601) (lf 918829990421299246) (lf 1384601) (lf 1384601)) (node (lf 105015240155303) (lf 9150620987438333214772) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027448525) (lf 936852085981970444) (lf 14027448525) (lf 14027448525)) (node (lf 8389566565) (lf 999917877820325958) (lf 8389566565) (lf 8389566565))) (node (node (lf 1204243) (lf 1144027564110495822) (lf 1204243) (lf 1204243)) (node (lf 12819308695) (lf 1135033558256894052) (lf 12819308695) (lf 12819308695)) (node (lf 1777753) (lf 5903633724897170210836) (lf 1777753) (lf 1777753)) (lf 1720444884832141374)) (node (node (lf 51129237069845) (lf 837765192095219740) (lf 51129237069845) (lf 51129237069845)) (node (lf 140200551866543) (lf 1130507970409906202) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280644) (lf 999920073622388758) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3506491)) (node (node (lf 3825606697) (lf 9371729710346070769708) (lf 3825606697) (lf 3825606697)) (node (lf 13893198019) (lf 124808529936464) (lf 13893198019) (lf 13893198019)) (node (lf 1941677) (lf 6789194542823244169252) (lf 1941677) (lf 1941677)) (lf 3375481)))) (node (node (node (node (lf 1204363) (lf 95666437472263) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 1144008871808548908) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301325) (lf 124809469689944) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040714415) (lf 12617908272) (lf 16040714415) (lf 16040714415))) (node (node (lf 42333143965709) (lf 98962757812231) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288703017) (lf 9371873843126332932172) (lf 3288703017) (lf 3288703017)) (node (lf 14564352197) (lf 999880490666328078) (lf 14564352197) (lf 14564352197)) (lf 17114783959)) (node (node (lf 12147957909) (lf 138546787336199) (lf 12147957909) (lf 12147957909)) (node (lf 8120639513) (lf 16845471756) (lf 8120639513) (lf 8120639513)) (node (lf 16711884953) (lf 972880883537870868) (lf 16711884953) (lf 16711884953)) (lf 3260685)) (node (node (lf 10551816850932691550222) (lf 918836583665713180) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 11953832472922519257092) (lf 1022435873407041568) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500755017) (lf 12617728026) (lf 66527500755017) (lf 66527500755017)) (lf 3244369))) (node (node (node (lf 122887) (lf 6711115781) (lf 122887) (lf 122887)) (node (lf 97318390292621) (lf 7896134300734210031662) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920480632667160590) (lf 8117206980551277395980) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 958515) (lf 107764488110136) (lf 958515) (lf 958515))) (node (node (lf 81605370723237347941498886) (lf 1116994971095728186) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148170899) (lf 963883576666538062) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269854691476) (lf 7010483402019495477262) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 136904835801273)) (node (node (lf 5972959257) (lf 1117019160351539302) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559963) (lf 1022407285298987028) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114587351) (lf 7010456384819777716246) (lf 17114587351) (lf 17114587351)) (lf 3359007)) (node (node (lf 55528894341157) (lf 1144026463994478620) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 1022413883576811558) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 96767761055776) (lf 909355) (lf 909355)) (lf 3490139))) (node (node (node (lf 1106053) (lf 963864887183458348) (lf 1106053) (lf 1106053)) (node (lf 34637904994343) (lf 7896134304032744914996) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781587041621250719886) (lf 6493974566855176880140) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023603) (lf 107764890763326) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 1144026463994478597) (lf 5436219409) (lf 5436219409)) (node (lf 101716973625493) (lf 1117010363385856086) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631447) (lf 999903580410855438) (lf 122609976631447) (lf 122609976631447)) (lf 14020088513050675347548)) (node (node (lf 6107127827) (lf 1144052852877934716) (lf 6107127827) (lf 6107127827)) (node (lf 4228341807) (lf 1022438071759241238) (lf 4228341807) (lf 4228341807)) (node (lf 122060556402848) (lf 101165136543766) (lf 122060556402848) (lf 122060556402848)) (lf 3457327)) (node (node (lf 11745419427) (lf 138546787336220) (lf 11745419427) (lf 11745419427)) (node (lf 14564270277) (lf 15235153968) (lf 14564270277) (lf 14564270277)) (node (lf 2056363) (lf 7969876233336327274528) (lf 2056363) (lf 2056363)) (lf 3309929))) (node (node (node (lf 1138699) (lf 95666437832750) (lf 1138699) (lf 1138699)) (node (lf 131404458762415) (lf 9372080995515052818484) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027432137) (lf 7231979437793722482700) (lf 14027432137) (lf 14027432137)) (node (lf 2040053) (lf 120960238452816) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 1035945568885194757) (lf 10403094675) (lf 10403094675)) (node (lf 12819259559) (lf 9298276032309361573990) (lf 12819259559) (lf 12819259559)) (node (lf 12691900403601495359512) (lf 5903651739295679725588) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1148555360443678910)) (node (node (lf 51129505521677) (lf 95663551791132) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228325409) (lf 1022438072027676698) (lf 4228325409) (lf 4228325409)) (node (lf 1892455) (lf 846764701210902554) (lf 1892455) (lf 1892455)) (lf 3408193)) (node (node (lf 11879653543) (lf 837764095402262572) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921925) (lf 1859772) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 846777896021721124) (lf 1957999) (lf 1957999)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p26855 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x125424b802a9ee31b6c1ba8e8889e71b6c2794f6f9e9a2972279c3750e0113b6279865d09d93db630885e29ed70fe41fb802a8dbf1b4436f8f638ec23d86368868f0c021bd27afc3f11e713d4e29586e50bda3d2629b8a5c83bb1b6c0ee8f4903c629da7a7c3770dfd3d26343868f14fa3d1e1bc86fe9e4f17ac53947e18ad615bc0f247bf8e161f842e244518b8a200c40987e083c329b436d81dd115207847a387bf13f208742fb845105c6178c129856b0ade0a940f247bf9e8e0fbc30386d10db607743df8f4914f617cc2f1856b0ca619a453b8f6306921a3c0ab8f528f7f181c79347078e0e1efa7a3c6071e9e27e47a38f278422088c7938a309e6714c47ad4f2783a23ccc1b3829b1e4d3d3e30386d11e9e0d44539870b14f6266433b85e7100614c436f4f4787de181c36886db03ba3d2453d85f30bc6194c7998f5f102a1c143dc8f6683c329b430385cd1e8e07843798811102a1c2c38288030f723d8453d8f5d0da23d5c3714f698d063d8e36d8f5e9e8f3d1c52e8f630a5e26627b1c6d107de3d8c7b3cf370a493d962f6852d1eb53d8e3038f649e8f178430388a9114a0fd47a389f91e9229ec7b18f658f721c1440a8f329ec717347b0c6db13323d843418f5e9ec30fbc368815b0a493d7e29586e89e9317bc7af4f4785920fbc30386d10db63d3c799870b102a200c38287b91e923d1c1a44f5f9eb63d7629889989eb71b447ab86df1eb3200c38587b710223b0a7abc3ef0c0e1b4431c863d0de63b342904f55900e1ee21fac3f507e600aa7a9c5250de63b3676687b89ea3009c0b24f4f90223cca7a6c53313313d2e164802a9e930d4453d8f2513313d1e0ab80ff021a14a42928999091e14ac2988a6714f61a0c28284be9e8b3cac40b4f438c861bca7a0c56d0ade00aa79dc5f914f63cec5394f3f8db60b041a54f338da21bcc37c868f06ce3ccc53b4f3d8d221bca3c7c7ed0f1d3c7e78f84109e7719dc3704f398bfa3be279bc15b13313cd640a87050f72204438588030a5a1b7c31e85209e67078c5184f2f8da21bd2796c9990a6229b2765cddb1a5a05ec6424ec984460a4a0eececb0c1e29f47978ec914f607742f38a728ec33c5c40841dd9d963b2453d87610c1e29f40ee86cf0bfe1bd4794c8111e3b1c2c40186e08ec319dc53947098e121d82764cf1d0b8e175c7658f2913f23cb452d899903ba076c51885ff1d9229b2798c61f14c53ca67658f290c1e29f40eec68f03ba29da794cf291e393cbe1b38f2e9e533b2c2ff81d11e523cbe0ed8a309e531b447944f2d86a21142795c7fd0fad3b2e765861314613b2e7658f1d8c1e29f22c4c3ad0b113b2e765861114c5078634781e09d9729b43698f1d036617fc0e8860d14ee1a3c76589f91e53084c1b3829b0df63c9e788826a9e2b1fb43f24ecb8c1a29dc34785ff0bae171c765825305320d9c05e8f149d971a3c1f78ecb13313b26369821706da057476486fa9d971bcc40888150e161c1440187b91e4a29ec1a88a5b02ba3b2a792c6d30a62148431e86e283c3078453b46f38da21bca78ec6131e393c8e29c8f218d061ba278fc7b710261e3278ec8a90c1a079278dc48f07de14a278cc7b71e2f204c4014f158da21bec788826e9e271fb43af4f118ebe1fb440c4f0f806e04040904f0d8fd61c4a2c5c2c50cda042418742ed87260eda13dc04b0b1609ec0f242e3807607f40d981cc82070b8c32b82ec815b00dc12480ac8203040c080866c9e170aec1a14f098d4e04aa783c613016a02b42fa808f044a178a782c2b9061d3c0e01c82b9058a0482745c6a51d15135e2a8863289a3134426b866c9e0300e40a6807c9dff15ac2c785e29dfb06cc0e54efb8d0a0b9a228c1ff03fa094a1ccc45107320ed21dec3bd1df60eec1dc8447072610a277dc3d507ae10a21dec45107793be636d821d0bc53bde30b83f10bc500060058001073d36d60fc81f51b693bd6025820100f93bce07f812089c703fc0a6812089bb138c26e866c9de305440d64eef809a0f6c03e4eed821a0592775c56b0db21a743364ee9849e3b8a773c0ff05be0482772c0e903593b8e01b80ac9dc320043a4447f88fe01f276fc6cf1dba149419a87b70c7e1c2c40186e69dbb1b3c3b787770e161c1c40187bf1db7148c292863d0b721b9a76cc36b1daf02f40d04ed58c96149a769c0eb015d3b461f2807c9d831b441b78ec11d5e1bea767c8130edd3b363828814847317c411c4ecb8da20db430482170df23b2675783369d8f0aec1754ec58d4e19b2761c6d10c0e0fbc37986430a413a7e0ad8e9e9d831b441b781591d7f085419b4ebd903a0e2c75dc7090f013ae60b0833a9d6f0b043364eb58dca16ec1994eb38cf217bc3704eb18db60b041a14eab8da23ac23b8c6d11d561c2c4018ea30ee21c1440a8eb18dee1be431c85b70dc13a8e19a863f1d453abe40a8ead900e1dc2755c6d10ede204419a86450ded08e605082389d530acc1994ea78582088c1a14ea586360e22751c3370b761b82750c6d10f6e1ee438587051006205436f85b70de53a7e1f685249d3b1b4430482130dea171440a88070fc53a6e33a831b0d613a663698161066d3a5e14d860906ce0e1c74ac6f51d271df4748c81310211bbe34186ee9d1f1c1c40d4e8d81420612745c56b0c32078c2cb43bd87320ef2744c6a10e01) (q (ReplayFast.packedGroup 6 0x179c32886c3062e1b6436686db1ece22f44a68363070e3de43704f67986e2f342c08c129ebb19642e986510b6218b47a9c3e30d813b86078807c8387070c60049118cb2194436081550d85070e0e186590ca2145436247dd9222243c03e47499dc21c3a0e1c1c30b621b6c3ee8f5317c218ac3a4832506aa0ab41218bbd03d22f341948ef49ea707ac0f88bcd177a0b6c17147dd83861afc2d885d30db61aa43ee86331ea62ea454185570cc6194425f4f5397c2036c612813f0ba618cc36d8a8316aa00c43318651098200f46128483074e0e4c6098045078a1c4a786c05d1e1a1eca541c2dd06ad1f7636d8f2d038618ac3a486bf184a306c14c85ab0b620c5c2ee86a9163e2a0c3ee8f4f8a6e10ba55acab50e21301e3d88ab58fea1e7a558c2ad00f91f7606c802f079e0e9c1c98c13008a1f742048c2d096e2d5409d871380ba1c4c3f587b30a051f7636c86db0fb92a0e58f8c1b0db2177436d842d181a101c3eecab115062ad41b18f431ec11d2660d85dd007a00dc2168c0d163e101c46941c38db219642e986510d5218bc31686c1041603cc1f181551e9630dc7a7822d054a09241218b1f177a00bc0fa8f530b521f744008749038606c45e682f51dea301c1b388809ea70f1c1e68c13181a013401e807c9e9f1b6c1ac4f4d8bbe174c77a807d008e0a5a7a5c939127a01f27a1ce93070d3cee40c87d91e513cc60aa807c82d31424277416782d2007c0b34f2d84920d62287c53d0766143c27681450ac53c9e1528f238c260a4a790c3370f6e14a2262c315061a04140a3812a897b12f432a84c494cf0e6c1c984ba94c717bc3724a5d8db218747a747b78ef21e0c3e0470b8db21a7430a86fe8bcb1b5c79141dd94ba29b47ae8a6d0da61c2c52d81dd14fa3c842f286e51006204c3db8f2707de298c2a18a67091e3d4a793ca6d0da63d9a3d4c7fd0f513aae3e387988e171c2c52ec5f314f527e63c187788e173aac4fc85fd14ba1b547a6870b1006204c3db8a6d07da058429247d98fda1f62755ceab1026200c36a85e50e163cec7b74f158b8a3c543ba4eab9d5629b276ac29b04d93aae3b782150b96171c74c8eab06ba29f435086fe9d570dbc74c4e9f8766164a53bc8110ede1bd636886f50c8a0cca518cecf100522a6401879390261dbc3db86d506c2058438283350b863b52385c6d50bca1b92382c3611d31162640188130f2507862b4858883bb07843dc8705102a1edc385880303ba29ec1b48eaa83c3077453d86d103c229744548f810b7a3d3453685210c860da437b48a983c229740ee8a7b1e6a29b237cc68f0c021bca0f0c5f503c10fe607280c283c3077453d86f91462088c36d8e9f1e4e07842b5866914e629dc1a586770bce0d7436f41e18da23a7c7938a6d0db61be4518822303c21484321863d03ba29ec45488a50dc6200c38588111d863e0437b8a630bfe0d742f1834b07ee0fe41638f4a9e4f3c9c5364f29875a160a793c1dd1f093a7e0ee8a7b1e5a055c3688fa114d91bb67bb8f4283bb07744cc41e187d20fbc79885e283bb0da479386f91462088c368861303c227e415286ed1d3e1ee438288150dee07741b9828e9d3f14ac3688e9f14d907861b481e09e4f0da41a889f903c329b42f986d102b6078440a87050f723da47d04edb84160cba0f0c6f91462184c3688f2103c214f4793847b14ce18cc348848f05321bec2de85bf0c0214a453b87b70ad61c2c7c5875514ba028411b41e18df228c437886d11e42298c2a281e10c0e1bec343868f14ee0b041b98e8b0fc7139418a46f9933229b40ad87e306ce182436881a71db629ec1a889f905363af437c4edb8a623e7a3f1ca6d0c121b4436d8f291db629ec7d487050f721f8c74f8fa29f530d9c30486d11f513eae23b845e9db73ca476d815706ce18247cf4fa19e42149429183ef091e298c29e8a669f3f1b447bb86f89e530d9c30486d11f3e17947d08a7b14e619dc79486f89f433e7c1b386090da23e843f187051f53205437c4f9f8a561b6c7ae86ef14f53b6e36d8edb0a563ea453d86ef0db6173c7cf4fa99e5a3b6a7d3c29b07153e961f884289e6f0f8403e4edb94da0d9c30486d10df220543828f371db629ea79bcf3706ce182436886f9102a1c143f18a6d0db63e8e3778fa18bca17e42fd8a5d13f229cc1f682130ace171279bc3670c121b4437c88150e0a1ee45368f3714f63a7e29d8a5d1d3e266279bc3670c121b4437c88150e0a29b476dcf371db53e7e16083489f0f3c3402e4f818da23e023b5c7c50ed53d4e79b8522899b123c2664f498a0a3e1a790ca6d1e923c8453d8f5d1d093d267908a7b14da1b4c7a988030e161edc79b8f489f3b1c2c3aa4f9b8bea18b27cccf250de53d2629586d30a4a0fb47a44f218a723c827cbc6130c653c8636d85f31e413e563f285c49f27183c37e46ed8db61a0c3764f918d3e1bf27c7c6cf0d221bda7c6c70510093c9629886d310222054385870510061ee479285b90dc93cd636983ed0bda3cd27c5c6db0bfe181c3048a6314620fc47c4c2230bc53e1e24984ee9f0b3d7453d4f8390261eda7a1c6d30a4a148c2de8f429db71b4c3dc88051db53e061b486f89eff1b4437c4f7d87663a2a7bdc6070df13de640288070efd3dde3678811102a1c2c38288030f723b6a753c6db1d4d3dd605b81a09ee7) (ReplayFast.packedGroup 6 0x24d43ca8599111615d45f7886d0cf6070c7da803b070a19fc5aa8dfd070636ea5f7c67b0ace17ac14d82130af208d43e687fd0ead2d5601b803b04aa3ecc10e876f1182204c159876505a10e1601e8935111615d4036879500d200dc31582af16aa38241c285e911ba10b41f88fba96ab01a4008805f007603047db8cbc965322b43f9c6811f611e0614d8b548aeb15d449a8fb90ae600dc01d867f1f6222b40df886d0fe60e143c04ab58bae18ca1c2c67f0fe6070c4458fb50f2a16ac4a1860500da017c00a81e5007a24d42b38037053218841c28fbd05620b0446086d5042e0ccc3ba87ed0fca17141f4842d0bc6237411e840307fe31da1c2c69b128600e401e86bf070a2ad433584c0956b02dc036805f002a0794445806b002619b418a812b017a137c270846311dd0e1618b888b0c0a3edc5f7895b0da21a3c74a83848fe7070c4458fb50f2a16ac4a18605126a159c01b803b0c563ecc12a8775042208743f688c10fca1b542e2888b017a23bc23b8ab511b915d633f8935006e00ec7d888ad037e21b47e085750f03391c3194575926a3ee433f85750386222c7da87950b56250c302806d00be00540f2856705323f147de8fb71bb61a6c44586051f6222b47e2866d091a01a401c801100be2fbc060895b19322ca43478fad059a1e0432687830fe53ef634d8fbd0d893f1615882c111821b5410b833304da3f0e78987749f8324d433f8fb1115a06fc4368795006e00ec315825504b608747d883569f7f0d5c12c4fbd80d6004c02f866d0622134c0954fbb817a23ba7dcc03d1f6e378a7d8c03900760ae47d84fb7834e21327dac3671f021a544ad475d90261d727d9c039006e00ec12a8211043a230436a833305620acc4568fb1864a0ba27d7c1e917911e5633f87949f5b0b3c1c24e09807600f47044fa98c26088c1b982969f4701a403682ae9f030d741b3895b1eef183c37f4f5d806e00ec3178e478bae0952700cf930e16135417a86c8984b18342ca4c0d9c8e38042b88e3e97df0d7418b837506f20c94460888b115a1b5410b82b3070a0ccc5dececf0ef92da6308847b0c592d56109826a956b0fb448e48bd8d32223628686c08faf145436047958a2a1a6c36046518fae1ff43ca41c38ca2070a3f8c50909d5194601c803d0cc6194438847b18fda1f3a3a4c039007a1c4628a84c08d9b1b6436d827d06f5174e30085828a371fd4388805c8a0311c455a805c8387140432886591eba22f42d985d30a3618cc0e187f1111a3e7c2d585990d9a199460d8ba90f621afc606807d0a2205240a78b551eee304c1e18fa300622da40208bef027a306c06e85d30c663e0411682a5184a06bc7d48bbd03e60b3c02e874903813ea6332865905c60c427d1c6770bce159c17481b70af21b847c5c7cd0ffa20227bbc6650db619441dc8029184a0a940e582e91eed3096332865903ca0c42606c2ad0db60d6460047b19836194432c8f9f175203743548c25079e04fc238879f0fea1ec428145018ca219647ae88bd0b66174c28d8633111a3e7c2d586a9086a306c5d480dd1f461b14612813f0a020eec7c580e51529140660d8c25079e10d43318659098e14043d887f50f3e11cc6068f8b09e20394769c14700f930361fe83b705da008c60684071da62c7a7d1cfa30a2201f40728f8b09aa30ca7d1c43507763e2c0728f4c9f4309dc0f24f9f9ed22f343624f678f5a1cd63ff87349e9b147c03e4bcd82a23d9a446c5d30bba011c026845f111a1afc5e68f4d1f17306c6098f85886e2ce27a6c6630092013432c84f111ca30942648c12979b01245b4487d886e1324472451b917a3d7424586590ca2146c362862b0b6621f454ac32900f921f66128be10cc619642ef85d30092011c025804d16d22ce45e68291182613c413084c910f928de3d7872b90021caa28dc48b0d7e16cc28d807d111b012c02486590cca0c423f8c8bd0b663d7433286590ba6194444686330fe21b14488851f1e891fc62e9888d0c6622f42d98f5d0bbe1fc41ae8f4d065201f407382930db21b6c7c28a9506ce28da7c2c36306be29627a6c35d0cca1964461c04900960c523f8c8bd0b5616cc0e18f5d11860ca43f848c38ba62234457c48b0c651fc635f85670db21b3433186590db601f477780491242257c461894509e218043478909091e0c9437d88af102e0acc33d87fd0fe219327a2c48b00f93cee3fa87b08e4b1ffc392488d917a070c7ae86590ca21454362832911192ec6347860108be0ea437d8f450b0522362d985ab0cb219443628bb10c5616642b386cd0cc617742e9888d05523d3403e8eef06ba09f4024894509e2117c300868f1e762422446c5b30b56196432886c517620c9431585990ace1b3433186590bba174c36d8f8500fa3bbc02480471186251444688af09e2117c300868f06ce085c159890911e20ccc79487d90ee93e161568f818db63dde1aa8c0097631b6436d895f065201f41568a2d064a0d540e78a7f037e2ec279dc6fb1e7623c27b7c79d0e37200438d4f6982a63d9e077807c986f0d7418649118092012c18848bd83863d7433086590ba61944317862d0d86244410580f3117a30dc03e8ef5009a16547b38944917b22f461bc03b007a30dc5de8571181922f607986510cb21b0c1058299122201f477a85d30cc219642ca804d0cee))) (q (q (ReplayFast.packedGroup 6 0x21661c282cb02c615d40e1880506aa15d4309869b1e8e22ec42c893911720d8c727485980762fbc7028e4f037e0d8c42c47598fda1d6245dc6790aea0d7444b88bb0cf200ec2f38bef168e38140df886897df00ec5f7886e917724e445d8862912f184c2d5859504ee1da2402c16304460b2c2ba81c31c111d7e28a84bc8e9300dc01e84830865058e0b186670ca61d22220c1a7167a2c340b6c17516d5058e1c281c302c605b422087f318ee1b3c44e88731126179c33b8804888305b4367806900da1a6c3f9889d10e6179c33b83670c12309445185ab0c1a16543b485930c5a074414c82af1df2110444b86e110161fb43af80bd04dd30960b687f310e60d9c44e82cd8cee179c5a3416d8d361fcc4588f93059a05b4307869b1f26017c00b806f0b5616542c9862d1c02111c1da416d802201a402f80c110e6228c44980130022017c00b806f0a7e150444d816d0772226444b8161017a0eb465a48458c2211ec23147cf9d260e22371c6cf0dc51de610b8ea88c4716ac34b8c24847b08f42f141638f9e1a6c1c286790d9e01a403681c302c62204311893906ce1de445c8845055e218c3b488bb8bde2d1c49547798c12085c15983330eea1de43f687830ebe20747b0892b0b5630943b481d1053209aa422c039006e00ec10e825910823b2c01c8037067e1f760d38d1118d205d46c546238d9e3e4c7bb82cd06ba22e410b82b306661de43c187c100d601a4036806f0a7e15043ee88fd11d2058478d41638d360e1433c82cb00d201b40e185e702c60abc3b4862306aa21142f38567007622ec5f7c1bf1c0922ee00a801104561b3c437885910aa21a4307821705660d7c30285e306660fa478a462380d201b415785e70cf20b343118845908a06fc45d4a778c2211ec31948bb807636ec6fe829b07022d1c44148458cf221544348367168d1da62d5860d0c5d188e034806d055e00ec447886f053606fc6fe42cd86ea3dda0b1c1c302c60b3416580690026004402f803b018205941ab8d8d1b6e063466442cd8d3600dc01d821d04b20b343118039006e00ec6dd8e071a2a31c41b3817b1049188e7bb888f10a20d9401c803700761da2166c0690022017c19f80c1007636ec665818d1b1d058e1c281c302c60b321ffc48f0a450b3634d8f770bce19e436783ff059a188c2d58949110622ec1b388058c12085c3cbc6e11e2e29da311c6cf007a1e5c63b86228f2f3d7414c8f77007a223c462835f17de08f44028e4c859b1a6c7bb8039006e0b342d58949110621141b38eca859b08742f3803d059a188c1b38883104a18342c98c251dfe18b4220887f1e6621e2311ce690ae2397a166cf77059910063f6879687ff1a6c7bb85e70cf2100463f888f118a188c1af8f5d0b320ffa63fcb4718ef0d9c1b188748c47179c2b386cf007a223c462835f0c460ffc11e88058ae23922200c06d00be00542bf81e50bce1a6c367803700760b0410e834b061a09540ab840110a20b3435e86210cda3be424683e9124a14c43738f190a4d10061b48b46859b223c4288365007200dc16685711a56320c0bd8dd8859b00e401b803d1a4e374c0bd8c7e82c70e142f386790d9e0d743ca85ab02c6220c1668c7711750b362d5835d0cf21b3c01b803b043a095414c86e1108a20140d388070efe0e2a0b1c05f0f2a0d741c285e70cf20b2c0348011168e33fc0608357007200dc0098011007600f412d82590c5608442f0842d02c60b346808d09031a326a166c0130022058c01b82cd0802344e2188c6102ea35fa218c16f02f6315a200c6cf105a20c4199883d02c214b476e43ff8bce159c33c86cf006e00f446283ff111e085c159833307d21dbc40987c9100615dc373852b080210c44704cff86ba1b3c01b803b043a0dd412a82590532188419f8ef910a20fa40d38d13007233fc0ad89249a2700e401e8fad0efe19fc28a8711100e12f424687b90a5614844924c77842e0acc1998f1d0edd31b64078ebb070d2fbe4628949111e085c15983330c1a164c6128eff0eea18b422081d10fda23cc3af860b04d52d1e3678f630dc1188e01b803d07fe0fa42f186110c4623cc2168b46976319fc3eb4b4787d623821ffc8c5111e085c15983330c0a3c521c2c385126a0ffc2ba886d0ca600ec7d888ad037e0d6c5d743ff870a196c3ca85ab1286166449a81c311163e043f988ad07fe21b43f2c1bf17dd0ffe44586050bb2176c2cc8567006e00ec01e82550c5610b446e83ff11821f3c4268bb1007200dc5a38b1502f62e521ffc5e90cf6159c36a821705660ccc3b7877510261fb43e487e50aee171420183ff162d2ec644585d10bb201a4008805f06ea256c060884d0da22ec40d388ef0fa702f45934385870a1f3e035806903591da66898db902f631b23abc7cf0fda1da21c2cc77070a15d430987950b56250c49a8011002e070c3ab82990c661f4c11183730bc60a4c222848307f51f4e01d87d31f620d5470247d38d021af41aa8db7070637fa3abc86d0bd616642b387d31f6222b433d85790f9a1ff43ab8235042208544608e0985820dcc65ec35b06851f4e34d85eb0b32159c32b866f0d7a15e43e487cd10261ff43e98757046a16fc10a88c114ba0dcc4ad830d0d1e07442c24c77870a15d44368935037e2ca25aac35905d515d601b803b054a086412a43859652) (ReplayFast.packedGroup 6 0x1b9c3b086f29f8b3a4429085bd0de53f063b086e09f7b039c1494fbb87260ed27dcc6e114620cd27dbc0bd19ad3ed624984ba9f67062c6b54de59bd6379421b8cc69f63040416b81209f5b3d542904fa1873e1dec02e4f9d9bda37942648d529f2b0c5c1724f93812203027c8c67f0a321b127c0cf8d0ff13aae05e8ce48fb719cc2cd86ae8f570fbc24787d50fb63d5475587ab0a5210fc0cb84ce9ef705340904f7784460d0a787cf0f0a493d8e04880c89d2f04040904e879d2e3a1a7a6c785073d3d1e29b85649e671a041734f29824a1cd43864f278122030a790c6950df93c762f385769e3717b43734f178ce23c562f6852d1e123c3e78c86e69e17039c06345f98bf214ec3744f09891e14b4783c3ed0a413bb630d85410df93b9e6638193195d3afe1f785209d73085c19d4eb581ca031a751c2130fbd3a5e72286ab1d0539861c983b88ecb19ec3b24e5f808a3982726c0451cbd32f636a8f2098b71b3c75a4703842a1c0a5e6c0471c99298e1628cbc898b230c262481382963c3a403c0371e0d20063678ea28fff1b4474b47fd8d263ca21dec04d07791fee36a8eb88f3315a43cc47f58db23d1a3f7c17d18b51de636a87788ba715a42e947ed80963e823f5c20b17990ffe36883fe8fd31b5475f47e78d9e298a3e5c14d1dcd1f1e0458eec8b0f15a42c343378daa0cda2bbc5670aed045601881148b0715a42c141c5806607120e0c03303810e7e01a839e814f00bc05340a9805e02a2051c02f0145029601780a4824b010409241198062046205fc03f017d075e02181d683ab010c0ea411b8062046a1d0c0350741076602181d8822f00c408b43af808a0eba37bc6d10ded16162b485848f4f201c3e5464d902619323d0c8130f4d1cfe409873e8e971fac3a5471f8fd61c7a3c3c7eb0f411e0e3fa87868ea31fd43a8472d8fea1cb23adc7830eb51d163c187448e7b1e0c39e47ab8f8e1eaa3a1c7c70e851cee3e3873a8fbf1fb47ca47cd8ffa1fea3b3c7fd0ecd1e263fe87cc8ef71dec3c447b58ef61ed23d2c77b0f491f163e287de8ec71f143b147538f8a1d4a3a6c7c50e991f0e40087c28f0b20043c2400f8ffe003a3a7c7ff0e9d19363f7864c8b8b1fa42e247178fce171202ec71700b91c5638a805c8e1f1c3c02e470d8e1a01723dcc36f02c20cd432586d1066e170c32285bf1e5e205440387b90a513bf63688f7a86671b54199433b8daa0cea19ac6d506690ce636a83388dcf1b3c37346e58d9e1b92292c6d30a4914a636985288a431b4c29045238da6148a293c6d30a4d15e62b385788af7159c2bd457d8ace15f26ecc0471bb111f62fb847c870b1b641c24ef38db23dda1fcc04707f1332623b8cc897df17d45f747498bea1d220e1c6d703853b2e10c8f269d671b647c94ea98db23e4274fc0491e1109ee0ff827a815b03ac05646ef8dae1bba176c04d05d93a563038f3c9d271b6c7854399809a0e62747c1fd1df9138e01c84e29d1300e477941e5809607921dcc04d07710ede02683b6876b01341da43bb809a0eea37fc6d90dfd1bf636c86fc8e031b643804e698db23a220e5c03b03950d2e36d834a816700dc05940af806e02ba090c0390241031602380c48193011c06445978ad6165a095c0490255031e02380c68183011c06040c3808e030a058c037016102d601b80b48b2b15ac2ca45938ad6164a0e4c03b0391073e01d81ce839b00ec0e643a7807a0e9a1a1c6db06850d1636d8344868f1b6c1a343498db60d22731c6cf1d651bae36b86ea8dd31b5c3744e01808e38026dbc6cf1b6d15d62fb85748fc3012c3f0470382c23b7474c400f8e06003a730c0df1cbf0f0c2804e4d8182024c724c0950bc5391e1dc856d073619b2709c5db0452089c33684998932126c0154e098bb6176404d8f409c0f374471c83831c3d0fee013801f07f51e6630085848df71b44303843d0df63a3c3cc4e0181ce11146ec4dff8ca6196c3604dd9812a030a6e9c22306e60a4a311c56b03c6188a6dcc5eb037e08d26dbc6d30da22bd26c6c6990c2215ac2d58e9e88c701f4777804708c534ce2b785db039a095257bc5670ad22bda23ec2ad08f934c672283831be534be67082611c2532461948c909a571a6433f85090d891c4624984c08d9719fc38846c98d92193c3654d298a3a1592640cc811a5205ec6ea451d8a3a3d3262dc16f02f6316a693c149028e1b1267fc61108c5332630883f108c132f64618025020a079418a4c91864e01f2624cc9102fa05fc6244c919a6605ec6484cb58d3616cc19386c2993f318c68581811ba9326e6988c9f086e34ba641ccdf1cc610dc7304c7f8032006c0b24bef8c2211dc319447d8c2211f431948978c2216c423c862c8f2f1b3c3cb475f807200f43af476f9f3a1dba3b2c5670f921d942bc82d10b320c5c36148598cee179c370c6cf0dc120462b58622900b087412a43858d2a3dda0b1c80502c61fcc44e4163870a1b3c2f386770dc2200c40987f310222fbc0b1857510b22014449835506c6393c34d889697df058c40281c30fe62fba612cd131a012fbe30988b10d2a3d1a42cc7f30d360e140e18163100a216452e82230d9e227433b85e70dc2200c40988110aea225c1608cbc912f0d747b088a30ad6225a52ec7f31161216634a8a5c900b0b2c0b1857510b2201445dc35517fd)) (q (ReplayFast.packedGroup 6 0x206474887b10eca15e415885990d8232d426881cf17751da6408876921e607fc85c4d8d8bd606fc34c90b11cc6202c40488030f621d9c74885790df216644c1860d1b1a164c4bd84d50c0e1b2486783170c8a0b422c4c5ff12fa43c44c2869921ca262485885f7206a261c2f390f5130615ac3068d8d0b5643cc2c98ef912f6119c1d483e90c0e10ec2c486e0a1eb43c44c29035130e43944c486f9102a3e3442c50358cfa40d2879c60d0b5618b2878d0b5130e18dc872898921df0da481c44dd89ba164a876c5e70b363af2875c56b0d464062874c4c1084612fa872c5ff0a7e25f280cc4932031434e34d830e9f2b17cc34186ea9e3b1bcc31bc8151f1a21644c046358c6e171c31a45ff8bfe43942cc90b5130e131c858897f091e3c544bc85f5218226242a286911e7a3f1c40c852b0f623e541ce8f1d130117fe87290b5130e42c42ff897f1e2a25e424186ff216225fc78a89790bea16dc2cc84c713121514348836920060fc437b852b085220641ce87b121a5439685a8987216243944bd897f1e2a25e4873c5f516d1439685a8987098e42c421a897f0a8a3c54307897921c717d4241862c8ffb15a43fe50e1828a04aa86fc6e71e323afa86ecf810d59436e3508eb6a1b30ecc35184eaa1a31be474a898321a225f286bc69b1d6d4356336810105763dea869c577130143462b58ec4a19f3f0437950cd8d1219fc4c250cb81160d1a864c67f218f124c7624ef78ad63bda75bc6db1d6d431640b87cd0d59430e34282e4a183183c37f50bf840a0aba85ed0b1069a3f244b050bba16a261a85cc0f3055d42de79785bf066542d62f985e4a1671a847594ea98c1e3aa27e5c5411f9542c633789810ce619ec4c289750a2a403a857c65d092a1b04856c3e1074d42ae383880d0dc942a65de8386a14f1b64350907ca14b08541994fa58d4a19b2114c66b212608a41a44f9588ea3e9275ec819102e1ec43e685790d5e06dc7ca465f8cbe0b923fcc1a706d23af479747a78f4e1fe2851c69b064a3c12850c5b302c601f235cc6bf0d720bec2ca41078212041c336509f8112038477180af20da030484ec3f10c3e402a84dc14302421a1474f8f030cd9426630c828ea12f038c0d6509581f20462219c5c70baa10b2215c4330b9a10aa213c427082e178a849c2c7044e0d22848c0dd0f3e11ac21a906ca11f000c052441b88360e9a846c5cf0bc210ba845c17b022d422638d80a7045a073a843c0fb02de045a842c045008235ba3b1c6150e010a8e38a876305451dee1cf877b0e450eee1ed83baa107193c32e84bea01717f48055081883212fa831c2b920c51dae352861903c61652210c4130842178a0edc04b0286076c03e431383e600cc02081331f0d0c2e189865f061501560d8805500ae1d4c3b5874d03ae0c842cd81c4895f127c257866c8217042c336507f81f2045a83ec2b90cd90bf617e82f30cd941ee181866ca0f31d34390503fa07e045a83bc0fb02ea045a83ac44709ca0ed2839c08b015d025e04b8164a0e30b14015506f810202fa836c08901c2030a835c6690cb60c4237ac6d520d61f7c3ba88190de941ae320864920d33cbc833ceaf0665419610281cca0c71a6c186457f8362075c2bf85b49e6f00f479b5061879e0374280505f8d0a3dcc260505d8b6e3cba82dcf8b0aed11be322833288d3053416e832e80b311a402c846ea0b30bd43e2c6a50b2d1e8e3e287a2a0af039413e86cd179941563a687148b531c543e285a8893312642774e6187aa3982829c53d077941460d881c0a09f09140e5504d84fa039415744cf8752133a825c21d209640d2762c6db05823b12825c657069140f6160903ca09303a405a504781c6031a822c08b02c9410e0488164997f065c65f50418ce21b8a81fc71f0e5d40f61b98223069540de7c390369ecf3d9c27f503b9f061cda81cc6890ded40de3d984fea06b17ec1a886eaa067078c18a503182b63fd60d38ff49dbb058476e502f86d24092816c0d908e63dbc053502b8bda1b92814c1050255298e53181e500420592813c365042609b2799c3251e65409640d880d1efe1bdc2db86390dcd408e0b083611001408610b87049dbb0d8476e46ff8d420dd437f4ff586ca3fd280fc34f0dd54076342900f8d36403a80dc68920054066342866c86771f0438389f910360cea30bc6170d460ecc2c95017837e19ec2bc501586e21bda19dc36f1efe1bdc2df86450675404e1b890118c123dfa799c2b91e651fd6350861d0fe91fee1b582170ff5403e19286c4a01b0ae419282e4a01708642f147d78d2a1f5a804c3ef0c1610fa803c3410cd9401676685248e133dac2f145c58e121712801c6e720031d8437b4e139c260d227ffc6791ffb17bc3734ffb8cf21b9a7fccea10dd93a8e3058ea284db02f4305826c8f6f1edc2924ff787de02f4305843c9dbb3b7419a4ff587de02f42928ff383421d143e04ff180ea0e9a7f7c3a709793fb62e185289fd7124c25f4fe99e3214927f3c34d04ad3f966e78dd71b123f8e19f81669fc308741a14fdf857619b27eec3690ded3f6e383881b0ded3f6634486711f8d3f5e40a8f8d0dcd3f562f386770dcd3f4e04980c89d270874749422984523dca7e8c08d1dc53f3e29785249f9b101c406873b03093f2e34e86150df93f262f786e09f8f3a8429085b90b7a) (ReplayFast.packedGroup 6 0x1f28a0c107025544fe18083070cd944f61ec83b4a277022407080aea27303f4095513785f20bbc336513181fe41123c2c71b0f0a44c289ac4a109660bf2899c20f065d44c6205817f073e002c052512f8026006c03e400d801a0024205877b014944b620580a4872b0e541d3512b824219fc0805129808a0e447d05127841e16d2892c2dd1ef5421e09b9086a24704340b5512185ba138a88fc08d011e178a88ec4d9223143ee01890faa23700c409d83cf21f52d362fb8b4ca2330524814478b81c23b8a380c03701d201f2222c445089e178a1d7c3c107220ebc1cf87850f15186e30d8700a0f30d7c3bc44538ce21b82140c45308b2178a13ac2750502178a054c0a920f2414288bc0fb059e045288ac14909b204aa889c0fb02ee28de09d8117146e13f2888c4df021204aa887c457076907160f481b10389443622b8f26a217124c284867f0981442604982750189441e1ea84571f753b460798ed0a20b00d41e58f86886310c4621425384a6096407580ae979f2f3c1c18be2a20702447a050ff8bb643fa880c0cf166543fe12c906504ad43f6192889e9f5f199c329839d098129862c08a6097572eac7d78bb8a1f73e1c3978116a1f3038487bc089018143d65b98171162543ce01d803704b1028e04180a2a0cb15bc832453b8a760e9a20fc41f015d2eae0fa81ef17552ece01a8033176543c6589817b168943b600c8061015d439616f889ea1a3199c32984c0a19b022406250bda17a2f6c0f58bc8a17b07e40f78bbe96730f6459c50b98fbe1dd419c507b80e601c4197503580f201ec197501f828a06b2807c6670ca612fc7c8c14b0359014e0a180529ecf17ec2f24f538ad6083c2da8079065d227e2b7889e97cb2f9c5f2840716213c76333865309753c3600f80ae9d7b2dc45b682cf16753a7e2b88b9896bb01140208b5c9cbf051c32d86670ad615b427884ef088e0eda6c6cc3519db308c3558bec99c715bc665c20903992fae226906c97bf123c2914b4d855a18ca59cc56b0ada13541dc482981da18ca413c827105201f2583c41913070f741d349118cb619a448844b9807212e24c0cbb916a20b3c5f5497592ea2c640bd8b4c92eb05f40bf8b0692ab2fac1c18bda89c330a40b984e0926316c431648a78cb6194c1f28f52913f081c0e6488797222e2c1678b3c8edb2e9c35ccbed07062f7a351cc0f183e13245b04591854a18ba2c7c4371cbd13a63338653097d13865c28c2902fa05fc5a88b1d097303fc0458f4086430cbc3548f670249013e020804f195d0c0e78684fc85af171c2e78292809f01140218ce7199e0b5c2c6858f0b220c8402786c10d721b0a027c04f0086333c17d8cd7166e2ce40228ce705ae164419081070b1a33d41718ccb060633b435588a70d460b3c0908ca08607010c667804f05c6332c59b8b39008a339c16b85910642163467a83030cda12bc25084b8864301146738043199e0b5c2c68cf50b22013c59c8b370cae0bec1718cd719960c8467684af096612e6671898319410b5e0278043199e0114673804916722cdc184830305f6335c16b84db09c234ac67682e30972332c1908cf485af335c0218ccf008a339c7308ce309d219fc1718ccb097233d4190857119da227c25982d68973080c25c44e9808a339c7308cd70086333c59c8e4707b20f6c7c88ced05c633d46718931199512e61ed85b4864319fc49886ab19c6229c25c82d7859e3282029c0fd0241013e0218ccf008a339c59c8b370d0a26043428043199e01146738b39166e013c0298147029225d466b8ced0b1a1aac67a40538d0a010c6678b39166e0c1418482fb0b1604aa027c04f06421a140218ccf008a339c0248b39060a0c241818ce11c8e078c38584e8809f0c8434282cb0086333c0228ce7000a013c59c8b370d520b5c65081190e661ed44aa804519ce013c02984c709b613fc67642d78d0a255434284e105ae34aa190c043199e221c0228ce707b633d41ec8ced0596013c02980510d560c843b687b50a0524c635585711261260e1678571113d2556024830906060bec361858d1c8d221e17d8cd689d325541b3888689c31384274866c93031384274907a92eb01e41dc839b061241ea4b0ce9f20f51a8e0a1814719420b3c66b46178d0617e22ffc0eb1dc5143e16086a5061d13ce07580f30859121e2fa848701d210ba1d9d0bb218226241b483b312fa1a4437b88151f1a42c437085b71e3913762f3898089a3055c231c48f0a510ece279897b08f6184485a898709a2209436d85ff12f216242f684dd1306143c30b83b30b5a16bc67f80e308c517fe30885f519922fbc0728c311799137626e898912fe42d44c390b112f214b437388031d221be22c4c5050ac513ce26e8989216a261c26884930b1214ac28284f30ab6120c4bc8f3512fd162626e8989216a261c268897f1eca25e429b8e8489e7181c86890cd0de51376268860f0d3e13ca268c4d10d0a13744c385f3203d13762c484dd1301162687289890b1243bc4c244dd8bce43944c48589130a17fc4be84d10d0a1a2415d90b10db620547c6896121da3af44c185990ad61a8c30684dc8b1313443408589201d2586268834f217a261a2c4c5ff0a1225f2268c97521ca26242ff897d21621b6c87889850d3226042c48961037e17ac6c689870be619f43b489830df2)))) (q (q (ReplayFast.packedGroup 6 0x1b9a919c76705a148c61058f00a453085c91447178bd61c5a917ce8f062148b60459148a45702dc14b52298c160fac3df51f187de47c2913c6a11de548962fb8254a447181c37952218bee095a838c0e301850b0e1619070a43f05648f4521d9cae39743558e38a43717cc374521986361a243ff52179d221d52813c03b00720baa15bc29b204d003e15b82b5001e1d1c0e052158c2211dc31852139fb60ffa908c6091e5d480e23b920323b11df618d877d234535d66f68d75031636aa907cecd1d7d3e263098f88a41b17bc7e040a78102033405342198c260862905c1ff055d46168c28beea41337c469a817b192547e68fc834aa36711dc8d951d98bea47626eaccdd1ace06446ea520788ee0fc42164fe187de05841b08cbc8c2b0b041ba83511fc1164e30a8592a40b1a7c2754dc798c237242038dc6a3bf17bc7e4829b0426477c40552038f16117a900c72d0f3d47fe0a38edaa3a3084c14d91d0a3fb05640d38184a3f73b3c2e051f9843a0d6a2e0c5c10c920cca8fbc16102b227821a3c34b068e0aec1ad51f5834e25ca8f9c6970b2547c630587dea3df01ec0f251ed82ae40f27b7cf6f08d547ae0d3815b0305403627b86b0822b03ec08a46818d0240328f4c35f042e0cda8f3c5eb0aed47962b486030fbd170e29385c3066d478e34686ae886305c4218416b811605aa8f0c35d070d477e3ac8236a123185434e85949cd3146c84847ab875a1eac3fe4251807600dc128461d8c3a0de473451dd82b205844ef51db87d21f7a8ecc47507e210ba8ebc34d1d4d475683d8ef0a3a70d940d3838aa3a302842f88236a39f01dc03882ae9daf069c76b51cd9a4231e40bd8dcca397082c15751c98302373266ccd6303223362749c21d05760d341a44425869a3a4a20ac415084a178a8e3c1a713cd47161f685268eaf447c057425384a6022c12c42d58eae0b528e1c0eb01693a9e1b98ea69ea3008c7a851c187d2178a02ec05d0f4a11aa64fc07500f206b2640cc81193e05f40bf8c44a37f08040f2516f81da45ba8dec149025546ee07781aca133078c84c50338d4a40ca8dcc099011610ba1fcc28f07f20a5a8dbc023018546d616390cb06953e3e1b48f8ea3670fc42fa8cc90f1610ba7d6cf3d091e3eb440a51b1811602ca82ec5f70c65197e327865e8b8b182c14d82130b893ee642c88031d9e3a4433b85e71f720cdc32285bf1e5d3fa62f386770af11df634486710efe1df47c68e9120ba1b82242c3ed0a5a3fa47ea447f890a11fa376c53102b61bb22e2c3ef0b8a09b28d7d0cb212542e610b86050daa42e28d6c29b042636e28d2c8030b7e46928d5c21d1d61086610c85f70bc546a60b08f7f0dee16fc2de8643197945d61ed83b4a253182405e91751e5d432e010802502c93c3e1f6852d1e1d31ae0508c6a811b02cc04690caa15f1b242ac86349f833f047974f4589123d12852c2b3214915fe0f4857ea14316c48504e138db6384a1e0c3c1225102a60f480a8893f127c8575061827e4182723c04d1c8d464e1e99192a28b07bc8a24fa58fc23e9273ec6891cf91e1606a8784a13703f484d41db8072076a699c5c91a6545761e9915c803b0f7400e4ee180923b8288bc139222d422e09b908a8fb71a2c3ed51398412466a87fc44d1e15106e1ee841aa0bf047482f50cd828644e2828c1e920a141d62e490fea0c70c9483147fd8c061ff2837c3d720e9412e1a8904aa09f03348374fbb840a413a3ccc68f0f31174e34785d28fdb07fc3f647cb80721f2a4bbc3b312ed1e2e044878a809f00fc02740e181c243323b1c69d0ec5172e1ea8fba8387172c0e142ed87aa0bb2747c03b1d1d42a61af90a920f1469e34a8eb2a34b3b3c19951a3834e0e228d0c3750709467e7668f2ea0d316dc2dd90688fc73a2c0f187e29e63082c79840b1874e008c058519d81da02d28cdc3e10b694426793861f1f25392602081350a350a2607280c522123922112c225051239228ccc0e7089a3c9a8cbc6110c621734230519581f604ec0bb8116a32707ec8c8c1410a35463e2fb8630a2bb05048ae4007806a1e0c28d8007073d4636075916ea31703947c941198e5e046200ec03d01da107403e801d074d3b461068ed0a2b303b48ac51898c220fc42fa85e29dc305147704fdf8db63f7a8c3c31b10b23e043ed51858bea0fc4664918384ea46060728bcc881b0fac20645f98cfa17e28bfc6550cba1b128bec56d0ad6199c32d84eb22f70f5c1db4295897a12ec3428e88851b0a542eb828c99d702f46568ceb099233928bcc80b0f6215f28bad175034145de0718f26a2eb1d0c40d51738cae0c3a8b8c0e922df022c771516d8bea08343158f37085139f633890ce9cef33ac73e84371ced41fe097907ea2d7139409551698c9e1302085c10d0215459e204818122cb02048b2514584ce45128b2c0cd0149458e0d881d4a2c30f8c03e515f886a131c1da515d8d56140a224c3d708920ed28adc45720d9456620e80ae883f03b420f5157889a039c06151458b0207623bdc4070ef645128aac4490185096e1f3915284a309442e7825aa0bf007c00d8013004a417a8a9c1530e013e9601281e5058a3e928a8c1552265453e0ba861aa29b0f6c1dc514b884602ba8a4c0e9015d451e0748ee2a28b036420380a48c37020c05245438d3e150c30d5143841e) (q (ReplayFast.packedGroup 6 0x16645b3c5c90ba218ba581ca2b0b36289a4a6c6670ca614ac25d493d8b3217242e8862f160624f42b5894d0b3217242e8862d17fe03cc10586670ada194c95e8469177615c4605803d07ba0e9c7989080927b16642e485d10c5a082c2b5856f15f224f4608858117960bd417d81e504f230145b3819d166d24f649e893901e6082c32d86690cc215ac32983d71e963cc472f8e46a5970a64965495785320aa41568a51144a3f244078ebb06ca0e1a4a6c94d0b36255a96bc537074d2c0e14c8317152a172496a816316054b5632d8669127a32d6461835d18db31b442c4b038b3217442e4862d114e03cc6484a958b32196c2e885c90ad6194c57e895f12b62c0c2cd8b050c5a18bc65a86c3114e03cc54a506b8cb619a42b5856f061e1fb48354e9f9d3e2e2a969c5db0b920954152837aa5a3176c2e48255054a0aac3f052cf92e606fc4f352cd8a622bca92bd2570aed4b2e4078ebb238e0e32964c1bf17714b1e10187e0a58b11d4176495592aa2e92961c0e91f214b06334865305d215ac61a8bbb17da2d4c1678a74a57f196c334827d04f20c325e7cbcf17254af62b7824324c708140e54293860a0a4a3c4c5e70cee3fa43c49262a3cf069c5c951038cce194c845c3df097d0026004908a8b0f06540c78b35170a11e60829102876317442ec807908f204ac1d8845e875f27c44b982b91d4e0dcc1a78f05061a27cc0f185ef08a6202c3d887d913e227b4345867103a2055c4b982b90d0a3a3c4f392bb05d2479c2c2858713c2433430184c7090a0eba831c373084a1a1416083252146418c74782e91a56433253cc3e520cd29d653e8a750b3629e295dc9f113ce166c4f652b98c26374a95bd2b71b1605e463452b782e605fc62e51f9a3f234440bf8c4aa3f305f48fc52b581de472a953d2a7102947e60c08c689b7717bc2294d15a3f20d12638c039006e00ec68a8c7102f636ea7ecc48f1fb14ace2d885b300f93eae308804d008e0fc47d552758c0e49d2958c6110b9a110c31651f38b5647ca320c2130bde0d9c30486d10a5a0fb43f3880b10061f7c748864124213b561098ed4a55f0c6c8d152ad8d423bb2894c37122514aae2648d7c815f02bc05a85f7223d48ae1c08e4e9f9f074491547e38582078c81e90330fc60c343b7c147205116fe83c876f235909be1f68fce84d309bc2df8268a553085c7f047978c121e5a3b8c52d1e350dbe1b781590ee14a9e7aa91a4a54b063466f5235856619e491a4fc38d223cba0f0c69303c109b610b826d1f863a6290dc683243547ee36a86e11016200c8fd928e88a3159c2f3845110b1419e2b585b48f2f1e5c952863f20cd4a9679786390f2d4a8e2f486770a5a1b9a38bc5670daa085438b520f8e0e206c3e089f908df0d8c237477985661de433c920ea54308240e5503b87da40ea94fc73b10194a766b2819119b5431e34190c6a07714bc292903b1d19078630181e0a477123c3488fc6a34b0fbc2925069811600aa7edcfdb0a493e9e1b78f2e9f37192c321863d06c641a491d91a50dc13b66342803b00720ba2518ca3124b11fee36a87fa8b8b0d942e24eb98c1e3e6a3fdc16107de4a3c3ba87bd0ff6192c294474182c20fbc76c87411eaa3ab4294864b1d713de67e48f791f4d3a8e2b38ea2a4531b54914529b9c4a15c46fe52999f02114a2e9c3a90b36174a94bc3631f814a560d38e8c9f8b3e0c7e250018d120d8c8004ea38bd63a8a949c373149940068008858a5231a444e94f7f82ce41cc10e825688df3dfc37b85bf08dd4a3e10b91f0a51b2064809457f8ea615fa3d5c6930f5547a68f48a3108a54a2e31385e2a5130f2428052878bea3e22942c0e30181467e8cf83fea4f30fbc93c4ed786ca3b5a93fc515247319fc362422187b20ee20efc1df04420a3a548c31b15170da43e79038950b0da477e49a995162a1491c8a9124fe26a2941c53d21994a06241842aa4ff056c29881671b5d2a1691c8a910a5614dc54589a9150a056c2f683ed215614928a1c3e5228549f667981911af948e630b8539150a26a454581670a5e48e293dc31b0cea1aba93cc6071f5949de34d86c6a4eb1a2437952739f1a1b920b4c49302d149c623083f7229949be1b489aea4db09248c6518181ca460430880c6a4d719f437445fb87be00f402380e51e610d461a885faa4d3052c7444e3d870238f2933c5f5090618c2932c01f00e20482931c8090dc149862478ebea4bb17d492e525f87da1f7a8e4c5bb0dc11ee61b787b89f131b6c7c451b582f64722113c2272369481e29e9244a02f17d490347d78bd6405a377c67f0fad0c8609a83208bf717ec37747a78f4e1f6a687c13721f531266248def1a1e060463345938d3a164a92ec4830c65496e2fa862d22da18ca905c27724153aa629f8ea8a4b3085c19952579f161b9a8c7c2a5231d49561c983a6a4a71cb483f45918bee184c2c852518c22117a927c5ed0bce26da384c6110e113abe34284bb097e0e94757524d897e130c925c513074d49260d98ccaa4671b5430482170fbd483e9198772a353483c9204eaf823e01f23dcc7b91d5e46a2923c2ed09814916249850521b1490e0ae91c58a5e4712920c6071e5d48fe304923e848f08ec12385e2a47f181c5215009817a402291ec21d055d48ee8348fc0a473056c6d752378c22461291ac3331462) (ReplayFast.packedGroup 6 0x109417b81b920ea0cfc05c8f5306524acc0d38852884b01ec0dc865b0bb619a42e488c3084a227c12a92d104160c540a3807d1db616c42c38c0289c3071c03d85db0b923a9c27091f5054a0d3444f82548a0f15d443744e1845a3a9c03d83170ad60d6c19291c70bd6069c4f989ed13e20ebe2298f810fb5071e03d865b0cd2071c1b9903d1d4e230c89083af1de201ec0dc86670b9215ac3298ba5041e135c117c22f0b69135e19490a0875f17442e482a92572039c31941c780f606e42b581c7045a0ebc03a84d7224e0c941ad8b930ba2172495a80f10c65135e2e885c9174a4ad40788630875f08b48e583af06b60b6c7788b0d171e08c45c543af9de22e4a0e3c07b0bb617242b783af0762071c44f820703960b6c12b43b182a246ea0e3c5d10bb6172412a81c709ae2fea1d7c07b0372176c2e4856f174a2e4c10781c7069a3d4c1d781cd04a90ebe03d832903722e9410785d10bb21724156862b02c64acc77780471122117c59380bd11ed071e03d8317037215ac1ad8a25144e28b419285e70cee28ac34592990d5d01ee0e3807b0ed908be1f085a483b71a2c8c341c58406079205ccb6503162e1203dcbff20d6071c0e281b90cb619a403d824905564b4418680b9069a0cfc02981db088226720b6c16d1679076e2ec85c9110e260431581a703b63d3c4df41db8cb649fc83389f107c20c6c5f240b980f60714602407b86b241ac0e381c5122206e432d86690ca602e41ad82e900f60cfc18681ff0fc101ee07e8fa3239e176c334856d0696076c1178e09209a3ad403d820d23b22e9458e8c29074e1384604840b137d08be2ec80eb23861e2c8b68ba5170a063459a41db81fa12b425b8bb303b614dc8e141db8ad615bc3f68fa31c12413475a81e7041a10d45d28bc91842010c830847b183102e681e926d20d604140ab92bf1f520aa415381c7038a244432d86690ca60d6c76c82e9022243340ed84c70a0e0efc1d88db7075e08bc57e895912ba28b456e81a717162e445938b9f037602e40a08302845f199c2d1822f144a287c2f3867723d64a7c37345a38a5614cc2988eaf155d08be2f7856b0b462be48e38ad515d62e2c586818307de08bc8f287388b4717bc33b86e7101a1cec0d38182875f418c1d745199e323ff20e3c1c720d60b9e0a291ba85cb01d40d641c79222196c2e886690b9218cc07881c7203e0c420e3c5c90ba218bc31983e50cb615ac32981c70406054c36285b4838f17442e4856b0c6618bc1f280f1040642842da41c5838a41946718b66838b06dc01d89110372196c334856f0ca6071c173851920d608140a180fd03960b947a082a5055a1f8418681c506f6384c7c880910762168c3c491e713cd168e52c89f315ba069c3e94519838e14640dc8bfd0412168c5e741c78ade4af40e392a116cd071e95e85190372071c2d18955038e0b84333856b0ca6419c89c85a587ce13022d1cb67193e419a28cc65b0ca61b142d189110ba217242d2863120d6052428c82e48b4b00ec488865b0ba217242b786530b6216cc9508b4d0c6601f4693906a8b4716942ac85a28b4b196c32986c48b47196c32986c30c561db20dcc65b0ca6166449e86c30371167e20e83a68b3b199c32984c285cb15bc01d82051562072a0ebc56b0ada136c1dc41c5a0d619a43299065257a433417341b98b322d9c54a81b915f619c42b58af90b42167c49e865b0cd20a642d18a251f92203c75d81c503fe075c18686ab23c107162d181b9127a2bec2b781cb05ca0d6c54a893d03722bec2b785a3039615ac57c859f0b4207143388a251f92167483586690ca60ba496581430d56471c0d68b9e8b4716740dc893d15f641ac2d186ab17c64af4602834d1cbd168e2b58be917f20c6c95e8c05069a29d20e2c65b0cd207122cec1b915f615ac49e906b15f216842cf8a950cb619a427b814903ae144c7a581c585520ab43f08c370ad62be45288605053219c449d8937144a0abc2f78fc90426032c4ab880b063e0c6c3ac8f130e2a08d43c0874d0389075e14c856b15f21a2c338893b126e196c33482ab054e07fc5128a51061a17bc7e491df042618141ae880b10123de43ac8f130f9a035411a87810d623a6c0e2831f20a906e649e8911152a196c334856b0ca6179c33b8bcb053241ac2ce894712962c042d185a51732114c405880f0eb23aec67682ab054e07fc5818a53061a477c8d6821306ba29d411a8c6d07160ba42b881b90d560c7c06a87150ea6075c5e084b1178d33b62b5859d1602166449e8949179624448358b990ba2172431692c119da03cc0a1916085cb19a42b5865305ca29d418d8be2973315ac58089490cd215bc3299065257a081417381cb02860ab403e8be30d56144c5fc459d927a2f2c835856b12922a5433b85e7122219a42b786530b3a42045cc9065257a3eec10282e7039603f40a1822d1e823d1403f8b1317ee2164816840722f12e668408baf127a2a545e5859b20d62e6472fc56b14ea4aec1ad8053034e0ab472f4b998ad641ac334865305d22e6495d8143073a069c8dd8e9ea1032a5449e8bcb0b3641ac0db8571173206dc2b58a75037e28ac15692bb00a6069c72fd01f110d2e6683586690ad6194c17492bb0286069c8dd8b99096e4b345d04c058cb619a415282ab04921f84969830c929325242cd89529797))) (q (q (ReplayFast.packedGroup 6 0x253601e86670ada01e403b806300e2054c4a683a688cb17642e880b71302117c2a88464930317642e4856d07aa0e9c23a842e8b1f02dc60585d10bb215ac27a858f12970bb4730853d08c1163e271858f0a96153c4a5494d9d5e1aaa4a5c0e9201d24ee0748f9109c11aae3338653074a12fc0a5912f0241167e2cf8a9d0a622a622cfc52f0a662b3a2c7cc0b09ea03a45c08c0f182e2fec9618b4f006205dc61384a90846307c05a813b049e09245db8bd903e2163a27ac56d07ba167a271c0b7181617442ec856b0d5624ec4a684e30116456423082ed12be196c27188530cce15ac60585d10bb202dc045915908c20bb427a894b22e23d9c4c086a313db054c77249818ba2176405b8461157a2b142988c2689c7302c2ec86670b9215b432984e322060e9c25f8559085d138e05b8c0b0ba217642b584d708c20bb4271895f982e10dc60744e3981612a42b582ed0cce196c275895d0d46138a4abc6770bce495a271cc0b09ae14ac271895692bb051481449578ba2172455f8ac50bce19dc4aac6e710161ec42bb85990c59253649d8ba2929715b404584231fe2452a429c049020a214a49ec54d097d24ee3558ba70cce194c2a7887c8373196c329820d03723e7c03191ba90fb152c25f44e18cce15b432983e109c11aae05b8c0b007a196c2e885d90b9215b432984b101fe12dc461893b173e2e845ce887d1e8212e48dc8b0d074e10241f083d517262e9422f8b9b224210dc5c886c70d562a6a43ecb9d173e02dc2e885d9009201344578b5908be21f45cd493b896e17642e4856d029623dc1d38ee5085d23de0a582e4918715b445dc3dd1167120c1d348af8cb6199c448c049009a13c2443c25506b521c607e8f408b0f011c2c348538ade15b401b90688fc307fc13c87e0905309f47c947ed81d23bc23edc0e31de11f4e10786bf14f11e9e02181ef0e1d0a4e2e885db05264b1a3c4c191164916962d287798316063459147479db222c2361c077035918c60718f908b4b2d640cb8b268b0f00e42b7856d012203fc01544e38b921792212c4251735135e2b68b06884b2e342c08ba487c7179c33b91791fa90b7e2649036845f3dec29b8f0c838f0f9c0dc416d82da05ec0b88b3a8373083483340b98bb217242b6853b085e0e9a03dc31b2151007685a82df003a01ec333856b0ca6083c2da85a307ce1094260401d803a257c05c807b0ba217240dc84d701d620a20dcc07b064a02e40dc85d10b922ff4117862e803b02e403d81b9038e138c192801d0b0e0f8c1d7822f17f90f8e1ee83e3129a30a420f801f1ef5161e2e885c90c5e00dc18b829901d64b54648401d80f606e405c81c709c60c94193814d006e199c2b686530b621afc2c384bb003a0e9c1d780eb045e4acc77780471f5623dc5fb8bf5086e2cba2c3c14d1ef6007c897841f01d60eba271c4e3041e1092271c5d10b92138c105862e89c711a45fe41c7817201ec2e8856d038e161c2d184e30c620e9c2d2820b24cd18c62e885c907ba18c412483a52385169603d81c70b0e168c05c8037062e196c2e886670cd215b432983a721d2499c0aa829901d63cc465a8f4a8b4715ac107919a8b0f071c05c807b0cce15b43298327064a0ca400e83af045e138c1f086bf09c343a41d343af8ba21724319422f81d60924936822f06a9071e0e382df89c602e403d8b6701d6092493691cb207a0d620e3c07b038e1afc868422fa07a472a0e3c07b041e138205cc07b0ad602e40e383af064608bc16f8587227213822c3c07b0172071c1d7822f05b6138e0dc8bfc89c3199c2b586530b4a16d2117c07b0172071c1d78323045e10962348bfe877f2c4c5f9840717ed08be11780b9038e0ebc334865316a908be03d80b9038e0ebc19186670bb617242b5865304b20b7411785db0b92095415280b9038e0ebc03d92d1045a0b2c0dc8bb917922eac82881b10e8e1d3c0ea83bf05ee0d9460143bf8cb619a41bd8314875f01ec0dc85db0b92227c7a98fbf06aa2ff20e3c0b900f606e42e490fd064e0c9419481c7075e08b41aa8bfd175e16c426b8f4b037e22ca1d7c0b900f60c942e485db21fa071c7df807b064a06e42e4887106aa135c5fe41c7862e176c2e481c7075e095445d43af81de0aa4156835513ee289451689fb14020d7c10b85e7246a1de45898b9302fe4b3a0e3c22d117502e603d81b9038e138405c83af064a10940e380b9077e0ab48fa43bf8ba2172445743af80ea176c2e4856b20f6449c58e83af23ea0ab47f343af80e61f845e483170ade08b40e58bb904622f6c5fe80e505ba2cd45a8817b13e6279c1d9826718d902e627081c700f60c5c0dc856b017208b48e584e3077e0a6c1d78a50877f15ac2b78bdb161e083c96392a10b6a0f6c1f083e7005e03545df8bad077e0f945e98bd117ae010c0f48bd5072204fc38784071e990ebe2f58a5914a60ebc52b44e380f608b48e581b921fa0c9419484e3111e22445288a3525664b22271c07b06520c9c0dc829b09c62f6c2d88f4a89c701ec19281b90b921f9414d88b309ae2f6a212c22d0bb619a41ad834909c643c44f383b30fca267205cc07b0bb6172405c803b00d621bc12c8255069a058c76d40b9838e47d40e3807b062e06e42ed85c90ad602e4192834d04b206dc16f90f113e6279c4f689f10f4e3fa205cc07b038e) (ReplayFast.packedGroup 6 0x2de2b683e125ad019e59b894d212d0196605806500ce02dc60580b9036205b425b84b10b9217642b683a7085e174449d862c836317442e4846c82db15ac21a82ed12be199c329887d0ad610d4176854f12bd02e64618c0a816f15ac21a82ed0cb6199c2b68b9b086e2e745d183dd09ae13d41d38b0d07fa00bc06691650e3a3cec05c84b1173e0f1405b8b5909e21324724813513a2079c27f85a10d52419c5d240b78ea22c34066802f007e02dc0b68ba50c560a4c5c78b8d04c207ac0ea842503622e448728b8a8173199c329893c80cf0194605806701722e6c1d2856d07aa0e9c2b58e6105da013405b85d10bb2199c3298461167213945ac842321d212e42328b6a88470ff42ec85c9161a10bc8b284b70e3a494c59e43a58ada0e945cd40b9981615b445d80b8874b0f741d3815f8ad64b1205cc0b7181617442ec856b129602dc2e885d908be27142ec85d1016e117c2b68c0b017e0f841d3815f017214dc4a640b998160f8441b856d074e16642ec8f370e02121c05c852b09c1057e05b85d10bb608341018bd317860a44130897a817f17442e4862c80cf019460585d10b92019c1d280bf0c5a199c32984d702be052c0dcc0f10359057e2ac84be817f0ea405f80cd01a2057c27a862b161d057e2b683e1074e02dc2e885d908be2c5c211894d106e1c04106820302be2f541308bc4817f15b41f083a7075202dc27481b9017e020429a40bf816e0ea40dc84e90ada0f841d383fd017e1c9c38d80a50a6b120c0afc56d07c20e9c2e885d90bb6117c58b8423106e25344bd815f0e0106e61f0803d037113a61f0803d04ba4b1c2748bc504c206e45ea44e98ada0f844594425878a46421d2c56d173a0f7426b84f5074e2c341fe802f01020334052871d0e321c9405f825d074a4b1c5c682610c562e3a1d2c72d007e2e941e3816d173e12c459e907f16b20e945c8813903f6146a1d2c2fb171a099c17b8b9482db0f1c3a8803f0cce194c27b9193097e2e448728b8b03ea39245ac82f705f62e548a28b8c80cf0ea403280b70ba21764233845f00ce05b46058ba109520ea42b689c5084a0e942cc83e10a7613864ab89ca884b2e7c1d4865b0cce2d6427884c913810e962b589c7138a196c3298ba5084a166c4e482fb0d8d05b603385d90752174405b846708be0194605816d185603a432d85d10cce12a425b842309c202d47b389cb0a9613ac37e8dff1386270400e8fd9139105b6605806500ce17641d485d1016e119c22f816d074a12a42a5865b0cce13ac4ae86a313810e962ec85c90ada10bc4a682e5074d05b62ec83a90ba202dc233845f181620dc01e85c91c120e940b6842f09c505b660583a90bb2174405b846708be20dc01e8e09074a05b407b80d3007e12a4274854b183d13a62a58969138a15bc5a7911b03ce06ec0e58bb6874b0ea432d8667096203f427889c1096e30742648b5e82db17642e8845f138a3d9c4e586770bce17442e4895480cf0ea41e180651816019c1d2816c89c7199c2b6865321160e9a1d2c52b0bb217442338c0b0b9215b41d2842f074e11b61f0862c874b302c29585d90752174405b846708be0f0c069803f01d211b44e184e9129a20dc1d2870103ce0ff441a856b138e2714333865308d61e7c28d84e3167612fc09c851516e227242d1859b1709138e25884e316f913a64d880b50a5a3d9c4e544e387fa0e9423587010f3e079c28d8e4902822d5c5b8805305ba2dca236c0e90bb20ea42e880b708be41cc605852b129a20dc2e885d924b505b62ec85d1016e119c22f80d30ada2dac0b6885316b220dc25c8b3d09c60f7c1d383fd20fe1cbc3c3846c89c714ac274416d81a62c3404084091ede02920afc2030521019e2ec83a90ba202dc233845f00ce10241fe815f0ada0e9c03c807513963d9c05a81ad1619057e29689c280cf0ea41e1819b01a60214235879b0e4a02fc12e879d032e1f0c3cf8f3b0e5a055c2ec85d1016e119c22f85db0cd2019c0af834917f62d6c5f88bf906f6465429f90cd1689057e29585d90b92057c21789b082bf14ac0af80e9129a06b20afc0b70b4a2e7c8ca8b3d00a6433416e84c71722050427e40678a5617642e4856d09620f7c1d3842f0a6a057c4f685a5172a2cf408b82f702722e42032c0b7181617442ec856b09c601945b5806709ea2e740b68ba102ee2e4c59e846508be2e6c21b8ba3033605640ad85a5150e2b245658053219a0d3c29f801d059a2b3a232c0b70ba217642b582ed1cc2118427285a482db13d45ce80d30ada12a425b8423173e138459e83a702762e94018807507aa2e4c05a8b9b049e092421b8db51c99019e5b58b0d02da05e425b8ba080cb138c605858f00ca12dc605806500ce152c5a781751635019e60580650a962e02032c0b7007a15ac23282ed00ca019c1ee91031c1203f42e485d9085e194c374891116f22dec5bf84370b3d01962ec85c90ada0e9c21785590ad611941768667007e02dc01e8653097e1aac03281e71c1203f44888b7d16162de45ab83c5005e03344fbc13509920c0a488c91102f2065c5844911832e2d7a355c6670ca612fc2e485d90ada0e9c21780f1129a15ac23282ed007a3b84355807d13ee30ac0bc8b1305ba24424fbc03f16fa2c2c5bc8b57078a00bc066813509922dcc16e82e116e22db44c0c1f30605)) (q (ReplayFast.packedGroup 6 0x168e11287f30b45169631182248b4720547c68e6310b222722c7c225074a180431189148a77089429c875e8a531a5c2d586c08a0f08941d28039007a442c3af86cb0a5614dc29c865d1faa247448388dd07da3eb430089430b562ec2266c57510c50ac60d38a8a844b133428382250a7642d449a81bf0d0a08b41588037007621341ad8c6a844b0894283866f056213342f886e110063a4487783a48a0f0e9411286890562168c28385290ce2163c29687711fb220243e685a50d5e0c5c18d82c11db222622d2c3a50ce21a242d2458f844a14a433884cd0b1e3f222d2c52d1e2a3f1c7cd88b68a53168c85a82b1074a2474483848f0a5223049079243109914a685a891d0b460ac41f68225120e123c1d28689207a055c294870710363f722c7c507099a0e941128689007200f440588090f621f3435686af09ee0c5c260866b1db2226c3eb890e8a0f16642d182250a0e163c48745078b3242d411282b10b4a3c5c28345a58b32089447e859b0ed624022d1c039007a124c28284c0899b42d411282b1074a13342ba868910da167e33887710b3b200c7488fdc899b15d4430422585620e9401c803d044a14ac29c891912a2212c266890309261414260866f0ee2200c7c186ec899b1a442478fc70cee24ba112c92f044a42d44a842258562089448186771e2a2462232c3ed0a5a3eb2158c2b109ea236a158c2b109ea234a158c4f50ce6159c1d286890b3a13dc28282b10fee200c35883170aea42d442d88dd0bd61b9c731852b08ca2252158c8cb074a1b4474887a1119e123c26686f70df21934091835d11b20ac4819459d8ce600e401e84bd0a5614e446788dd1fb2179c37388cb1eb6202c24988c70fb21304903853d0c9e23642e984ea8b1f166c3b589148adf0104794453b8d0a1a0c45644c5a07a0b047be81e30d4a1312283c9350b361dac4a143a58fea0e9434286831162256c283853b11c214b4492453b8a561d221d2c7f5074a14d647084f58a6e1d221d2c7f5074a42d44ad43a58fea24e449283ed09ea254c3398039007a14b428383a5062e4a8c78a88091006242c3e68f830926148426086432019141e3fa84f51272141c7ff880b0f621f5c2cc876b129113fe383880d205513d63fa803d0072442c485875f0a5614dc29c892511c2256c2f68f090e0e20347fd8a5c89d300e401b8c2489c7058433884d78bda3c3a236c1971aa1119601c803d0d0a3b6433584c288b3193c32e84c287bf20f4426883102c20fb476f43d79b0232fc6a543c7988634240b88d00874b22c415c874685db0d64100428385723b62140c5670f7e1d546dc42319f021aca112c039007a141425e42018d0a0ae48134093812617d48428201050635c40218d570502024c7478d55044a3144203885d11aa08c42b88d590c4e35ea141c0431aae0a040498e8f1aaa0894628908507ae18a431292551ab235ec6b682310ae22192140c5f70125089604985f7007e1e2c65642019ada02561ea9254812700fc656809301c635440728d590086355c04a82f50706357204ac03f195a024c0718d5101ca35641c08d68812700fc65680431aae42145b18b610402024c22c8bcc8127031401180210126025477f91ef076d080601f8cad0086355c8428b6316c20a0c11282810185075e1b48361147106c636b86db06ad057e25084b30cd9043e11f8fd0817300241ce859c816f00241ce8f1c80cf3ebc00440658ad615b48bd405584fa0302004c065181602dc25884a9017213d44ba805505da019c27183fd021e1cac004907f161e075c584838105ee2c52087c06500ce04dc60580b7017213d402a82ed02be06c42cc803107be00f40878155040242f4236870f078e30420afc0b9181602dc25484b102be138a0ebc05500ca2c3c1c18b108363019402a81a50eda02dc05c87d31869002638d872b0011043e02a86b900c902e602a83ae80cf302c05b84b116a5015660580b70b9212a425884e30bb20154241842e80ab2ffc93680eb0ade3eec60584f5016e12c41ef8065007a199c334806701ba06c45a58bb516f6011c04487e10bf6421c7a08bc517ce1cc408782cf029201f410680551831019e5ff926d181602dc258806501722cec26b856f1f76302c05b84b101722cfc27a8b4b17fe49b403384a909c60ff41ef8065007a199c334804701121f842fd8f4116822d0c087804303d204f40eb8b49078639a205cc0eb181602dc05c80890bf64afc06040b997fe49b4075856f1f76302c27a80b707be019401e80b91e620e94232818d16ae15bc7dd8c0b016e12c4075803d07be3cc45ff926d1d7a13d45bd86690ca60ba42e885d90ad605240eb807d08be08340ff8b6f16f22e1421b8a6088cb019409b8c0b016e0f7c5968b2516662cac59181f303ae2cc402283c308c90e960328123074902e6032804901720e963bc878881730194591818d16ad02de60580b9016e0e92270c0e51051121e387871b090d135e0c68b2080130024052448782e2186a236c29305f62d72232c16f01f643ea1d2cc0b0172135c05f40b981720e92100c5d10bb615ac2b7820103ca3bd417a80f31f790e961d28064884b01244384423879e11ac60384fc874b06942b242ed81b603545874293808a010c5e14261827a2fa20d8c0dd2201019e0188033167d01960328ba71816019c0b6c54b1861) (ReplayFast.packedGroup 6 0x5d485c4163a16a058a128c037007a42d401d8299044a222c14d886d0bea09542f08483085908ae1da905883831a3435641bf8d2a3bb202fc0bd19a5004e0df90b500be22b4367822510e600f400988a50b5622740b188a30cee17d42fb86270c0a225442b82130536477c22884031c49004e02f90b5115a004c2f3889c8027094414c822b045a017c112887304d6224c1af90b5115a19c40098821005a114c40588091006203c3d887cd1d9e3aec44e9259070e0e2c7f485770c8a0ad418f831d03821ab43a683cb03521c52128c26b216a08ac1ab82508457017c112887304d6224c1af90b5115a19c40358069007201b40378fa310ae0d5414d91df1ef208ac68b426b80be01ec86088b0837f42d402f88ad037e229403d88b10c1e3aa4871889911363c5c44a41bfa16a017c009822510e6058c2fb8fa310ae0a6c71a401380be089443990b5007600f444e8013114a058c2fb8fa310ae0a6c94d4013a16a017c4568599113a01ec458860f044a21cc035806d0d52166c19788a30d3a164c42c88031d9e004c44990211135004e03580130501017e035806d00be0cbc135807b12a624e485a807b12b60c6c112888f037e216443788030bee3b3c83c88c505060a641b28c6c850700dc01d880485030dd47b882c122d60c3a135c05f044a01b4035832f04d60a04442892f10b2200c7679079218222fa140c67900da01bc18d828110b220243e682830b3216d4357868d044a01a40088ea91f9621ec0628fb711c50a0e140831b007600f4606428185020c6c3078037007a438c71f8c7511a6101c2058e411c86154c2a48e8685030c6c1128069002201b403788810b6a3f2c0628fb711d109ae85a893500be42d44a8831b044a222c036806b065e06fc43685f7218223041358f5d053242a2135c05f216a2544112888b2182230483c87730b3209ac754890684d71f3433a831b23c506fe112803b045a0a6c0df8fa31bed017e85a807b044a017c4ad888b126a0e140b185f710da16fc1ba88c080bf42d4112805f04d60e140b185f509d2234c43b85bf06ea22d2135c07b0a69017e2f6867f216a01ec112869b00be223c440838502c643041ae85f710ea215415990a5037e3b3c3b2405f8bda0ff485a805f02c643042fb8355234e0e141ae90b50072004401e86cb0ebe448c295854b074a0f7c416405f8d3642d403d806b00d2017c036806f1e962ec42cc90a10fca17dc43742378e16424417a8282846b0b0418a42339dd60bfc2cb41ab8d0a429a043c567126902063428ec680f70e2403d80810d12405440e8ebb0536021c8e98840810f0e241b3860900f60204344901510323c4c76a85670bd63a740438213053609ac40e8ebb0eb21aa411682251f460e2c11b8235019e06aa115c17b104d06ae01c803b007a01b403781ab1c4a4a6c2018e35014a15fc39041ab82f63462040c38905020d9c03d8609053606ac80a88191e263b5440e8ebb045a08947d18039006e00ec01e8dfd1a3238946398bdd0ffe0e2c11980cd010204e40bd8e9d0806029438e872d023506ae14081ab04562ca44a8422b8d1e0a0403d822d044a17cc11587690fe6228a115c5f30dae0a041c4836700f6084c1168609044a004400a892f127e22942f5856b0c1a08041a788bf0456470437a428180f608b41128fa307120a6c1b382130c1206ac368803b24320db4347840f0dae17cc27a892f127e17ac2df81bf0ad6183414088bf1bf237ec1f4833d0bc513d62f9822d044a3e8c01d87691bfa06fc495440f92a2250c49a8811235a07443aa875d0f010db61c4807b045a08947d1829b06ce1ffc80a8819103a1d6475d91ad0716103c420407b86da0e240d584f51f2a21b44a882510bee0a648798201043a22b403d88c089eb0db40d584f50a0e21b227ac5f30cfa1baa1b6c1ab216a21b42fb836d02c625421b6c5f7071206ac01b803b0d120db4460821d069a09544568367202a0a6418d8f4286db1a241c481ab06da085c90888151d5a0cdc0ac884c881f00e40d2838318e20b3c68c43898356089485a888a859b0db429d429f8d2240520d5c58f0b4a06ac36e82ec83570aec76c831709ea089401682cd103e215444088250b460da442c880f1d76202c3c78533014219dc2f6920d18da0e242de860705420a7c0d5840f25121042166c2bb1db20c5c27a82cd10c621043ff80a10c72477a166c3670c120aec76c83170db613d42f68677059a31b47e0829b0d2221a4875885e8b4b00e401d858f0d0a16941a68ec68b4b163c27a85ed044a169443a88b90c120d9c33b8fc10d121fcc45f45a589ea17b41128c770a7622044128fb902ba21fa2c7c5d30b4a13d42f6858f0dc1174e33b8679113916961b484f50bda08944398679110221645a3880311063a442d18f2f0c0e21e443f8f15240e21ea2d1c225007200f43448691110a442c43d44f589ea234c112887710b2163e4018e91202515d630691f28a77085c3cb45078bee058a274c5f50bee216a266c5f324d510c6111837321310e9601c803709d2344c6848039006e10c2112c53b099a089440a8f8d0a0e133449a4225844a0e9437c8623128513362ba858f099915d62c78507074a200c74886f90b4a15d4434458f844a00f401c910b0fe60e9401b85a50b461be448088a30d223a5433c86f311d6405c46c8f150b1d))))) (q (q (q (ReplayFast.packedGroup 6 0x185e019868f244620643d88fe91e4a20fa2f9c01111a2179c2f987c91d221bbc03588df119218563008f3c8bf719fc28a86950d8915ee1958f008a4f149c11c452f98a6323c2648c888a4f186c486442586c63cbc40a8ead1f1a1b8c31f8c5a882308e448b88490a6224b42f385fb1fa900462f6852d00220ce211cd0b5129e145411c42d58bee11f42e28b688473253c208886b006600c449985eb0d36407493f88ab062e19ec16a8238882310440ae81bf12b218043478033006a17dc5b48a7712661664152888906ce3cbc40c87b10af619ec80e88aa88231e540ae88ed0b3224cc2088603006a00240198ea912b21a3c1b48f2f10321ec42bd867b1156070c0b14411920a10e448d434f91ce3aa447d843912190ce6017803507da14b4208415d9226188c4a0815d108614bc30b88d682bb05744214239806600d433d857c82bb00bc01882390b7616e41a789a902ba061c39b8f831d9e149c3258338869f08e41a788670bd624a21a7c2390b7216dc1a789471f5a23fc3118941006a0024863434f8c4618544a04239884a18f401780350c4a235c1f684110f1a1e447c1875b0a4e490c0ab89a90472228433d89288473188c4a08033069e3a4c15d88670692084411c46258c46185c4a04425805e00cc01a803102b6061c39c87b10849188e494861b8bce21642fdcf8b0be500463c780108be700cc01a85d38cee15f2212c57d1251003e007842488f3003c23c45c5801e4aca161c00f058511fe007847e8b7f003c7a245bd801e3b822d6c00f1e6116960078ed08453003c1144499801e12622d1c00f1a65164e0078d288b1f003c648451d801e14722c1c00f1ed115fe00787ea8ae7003c7b543f5801e0fd229dc00f1ee514d60078ef48a23003c777402b801e00aa03ec00f00f9142636d816688b7182422d45078a2a407227ac9770536259a279c921121223c421c894489d30cfc1ab42c7801e199416482c7043a1c22262cee7033a06546a9449f826a132421b8422890f2574240c493213509b61b5826c88ef0dac3a0445b8d22467a228c6d3251d0e9630883a48877181c7d344398c061eaa207c0e722a90156072805488070dcc26243e783d2458a1efc6851fbd0bae34282ea85db124c17640938082024a1e0c68519950e961f8920287131b4c8f8438582b63b5a1b6c0350781083632a849e8027003c1f3820d1ed1000e20380070e3a0294001800b00250d5634282e2868309148c6433d9be6399c0ca8cf2866f37441bf8e3886670d3c75342ff9e06057a17ecd79032e33c2176c04d0092142434c84f085d31a248629222856b35bc21b8d70855f06540c98cac8507439c5f784770bea0fc4308856d0ad600248a6839d08be405c27990f7054a1e2a140c00f21ce2fbc10684770c220fc4664845d230a03941ed8eef0ca6199c32d90670a22349c277426ba1ce2fbc10684770bea18441f891d9085203ac1ce80091ebe3e24157425188b611542f1423786b20d6c1a082258d0a0ba2100c14722220bf20b1c2b902c5074e007914282c71a9c80c40c5805e121a00bc01713de2bc42978ab6802f005c299852d13b902ee01780cd0e1902ae8ac841f097902a60d3831b0235021e24986990fe101ee2c18651087501be33f84be80db0c9434282c11e660ba41a68e8e80d71a6433f888c80d334940bd8c7c80bf017c6ed837d1b85017e1c18e3c807b17f410f80ab04a900ee3bb89f90e0e203c29385b90dc900e61b9861304460a3a01bc00f00923b4a016c175222d005e4dd8531155500562fa860d090216b43164013806a101c1e48fa0801f003c112801700260ae476c8317002a220442c880f1d76468c4124015802a089400b836110e9005e1b28017002a004c45c800f10b2203c75d882d05723b6418b91a2802f00b4009801706be085c15c8ed9062e00dc42091a3177a487a01bc01305723b6418b800f0ce217dc42c8c6d1012200c14c87cd1d9e0ccc32286af0b323d72016c0170bee058c1af8217125e212c007885910063b3c19b815b1231005e00a8013216a0bb200ac00f0d9e004c342807b044a01ac0348039006e00ec01e806d00de3b1c1a690c1111e21bc42885ef04262494298801511c23d2c2b386770dce202c8f8901711e500560098685007200ec763807b2182214400789250a620d344378225111e47443ac880b2055004640586e4801f42d400788dd00260054342803900763b1c1a6886d109a0284112888b053600440358069006e06b40d38c5e802b42d446086d5216a003c46e801510da17c403d895b044a222c04392ad123a1714477401580260ae476c90b500f6256c35087f30022005c036806f0c1e17dc7548ef31eba29dc17a85b5076a1f12008d0b5044a222c03d895b00260a640088201069a23041af92ad11de09b448e4011844a3e8a007d0b504a200dc01e901711de00440348225018a222c02f90b500f6256c00985f502c601bc036800f0b6a1c2c100835d044a222c01b803d0c563e8c215842d069a14ac1f4884d1182247410b815d0f6e0cda007d0b5002624d403d895b0bea058c4a882371286166c01b803d202e01bc00b83b7002a01b411281e50c1e18bc477801100d203142b383fd1046222c1658039005a00ec1008fa31ce6382c67a8e7b192e34e470c834d045a15cc05d83910872074c05488c1001e) (q (ReplayFast.packedGroup 6 0x186a13fcdd904e909de13f82770b2d0c360c78e6684c7195c186425f9a5e097c1318cce9097212c4268199033632ba426ccbb033a3512425cce11ad6065c6d247e58fca3462424d27d1be51bce41286f30ffd210e08290448e6b41fc39481258e6a0492420ce651af2067467842c385860c3a163c669058d000e06c80028e33179c38c47e386e61f8a41fc12f212904960978124907b1afc8a846fd826e1bf220bc5dd082d11e6023847880f7180c03d40c581aa031241acd311c6520c60b98171163120b6416816683af0d940eb437f86c249ba02fc05f06fe388a417c5d90ba21182416c6db200d20ae626818119ed20a661d818119311cde06c87368fa334b40bb8da48eab34dc0c08c9487031d5470d8e3b07023702147c5c70b9e0a3a3c6c7d11a121e3469047d18fa237340b78d9a8207081408141cfa31a1d92081c103039d1f160bb87c4895312a46f748279be636c40c58d7c904b4adc6f88c9302e236ba411c1a71be5208666c8df28deb1bd46df481f81f63512408cd2502fa3742402c0d301be334a3ffd1f924111fde06b80d91c5901a60348dd0874f009c1d3446d88da36c23f9cdaf1a6a05d4649424b849636f23f8c3df02cd1fbe94e8dd08fd7356c0c98e228fcb05ec63947d18f1a05dc6bf43f58fa20fd469a81731a0d1f5e0b78d9e8f7f1efc71a437f9b7e0dfc70e47d398562e9c0b98b868fa30fd40b7817d1b5d0fd61fa8d8a8f8b060462b47c382ea31f23dfce0d0b0238a23dbc1971b3d1eae6748da9032e35ca17ec2fd1b5d1e8613e8eb48e634a74398475b8eb63742259c7a11b16354c0cc8dda85b312cc16c47a18f4236940c98d448f43063c7d942338e161a74119479b831a33823ccc24923851e5e3988791197606446a24791831a062c6574779a3f21de227ac6c709e91d063a08d948ef31de46f846f59a3205bc6ca44a99b5a062c6bb442b885612ac24e84a90dea19b2215c0b908551e360be81731a011d7e1ef875e8dd3432c63f857382ca15cc37447898b1a0c423b9cd4f033a330a3adc77318f205c46cd42bd8eb63272081cefb057a040a3c0c33f06b11dee15c8efa88170104205424b9ab2062c6c9423d849608f23bcc7ef1a0a05c4623477382fe05cc62b42d982be0b643af4769a1ea2e4a12cc5c90bb60962126c23f049a178a3b2c765239a05f40bf8c428ecb31848da8d08885712bc215475f829e3a5a3adc17b02fa30fa3acc2b904491d563aa837d0706375a3aace2106fe36f23a8c57308bd130e09c90fa8817011426140078816001a374c09108c10f5e37483d68e9b06646bf46d799fe0fdc1dc43d787ae1b5c658819d1a751c960c581931b45001e0038725006a146c38e840b225a002c7d047258e3a423a05dc0bb0e4a413a3a4ccd31b2a065c6ad4747a05236523a0cdbf0316356a262c4c519c2376c0c88d6a8e73036406e8c688e6f1cbc38f914e8dd31b5c37481950326328a066c737019a03640698c3a819b31940668cc08e6f035406e80cf18791cc66c58cc7032e354a393ce4708bd1c86102820b04491c6642c867720b51c3e6d48deb031635ca384c1370e11075620e90ac835f06bc0ea43d5809a0f5403e44c3807e32a2092c0f902490e6e1cd84c28e1b01044fb4709827604bc6a646fd826204fc67d4665806a3e8232cc6650cb20c3a1c8c3c907221dea37ac5c90bb210b2379c50903651bae70781eb1c3908c6338831b0462114a1e3cd13078d1ba669f8d81032232ca36bc6d70336063c0cc8ca48daf0f5c0c6818b194d11b636b846d031632b236bcd8908da3312363c6c70dae324c2028c868daf101c2048e6e8d8f39b4646840b1cfd1ae666984371c5112060f981f71bf9000e1e4800287eb37c40bb8d1087c305847c18ecf1fda3a6213dc6850ad61a9483e41d382a203c40e94001880a0f2406c846b0f3e1e743c1871b000244b2123c0e3221e115c8db41b389024332025c1b304f6012c1f08e8f048e0fd41ca46b3820e4382236c18d08d91ac66818d8102f63162355c17502e2342a341c3cf0a0519ce024804b0615080e025820300f9194669b816f1be516a663d8d2302f6373a0b4c69902d115c64fe815b12c900ce01a8033005e31ba1e6c571079a16a2326c2851c02178a141c4831e8d0a061408283246d18be0d38a908c3718bc512861b13fe1ee450c46398d3649fa30dc62f144a42d430d8a22857b0af40e5462f8c5e43044ff462f8fea27d485992ad0a7e282c50c8a130c53123c9544623a16a0d6230dc61b102a3d5431146258cda12ec1ce80088c472864376896c8c37404c37c89f5052e288230bcd23059e380a14bc61904460dcc0f1903d08060fe404882968be71d843f345d383a21e622bec6a70d4a3982121c0ef048642fa293c0e32219132e06c914e882f17342ea8417223e4522208c2b921850cd6325833487c71a5c2ba85ab07521b0427b84ca869f0d7c8fd43398da6497a11cc3ed1f59004611c84110022149a0aec5ed067100460ae80110c060d3c2cc85f321c6183c30b868f244620643d883e31f3220fa1f1c033006a179c2e94011802200cc01a857d0c2e1a3c3008f99107e20bc41a85e70cee0f8c94b852b04d620aa30bc033006a213c49b853107c515f60198035006206fc41a88e70a62179c33b857d23d61cec3e8434f886a185c30d834f126d) (ReplayFast.packedGroup 6 0x6c0a685c909720d6c31590a10ba22d3200ec5150cc210a42d1824902fe196c2e885c90ad6194c79086c10d8a229c00e85990c56083c0a6853914ee122c24185bf22fa019401b86a309e623344728f6511f1168e31286530cb6168c3624669828204fc5c8462582fe158a2d1c1510ba2172446044b98b460d6a220c13f17f105fe0bf854711b905fe32d86530d8a09240a6817f203a3a220bfc6530cb61b14124814d0d82083c25c84410c4a17442ed86690b920d240bf82dd0a9217941ad8f7b0b46006c49882ac897314541248625097202dc29c86b0897312e43b4853721d91ac6329865b0d8a092422085d10bb619a41a480b705ba15241ad80ad20b90926004839d0cce1b2a056c5d10b9202b40758249003224c435844418cb6194c22087d30a92151c3628067045f0ebc075901d045d1f4e0b386250fa51da632d85d10ca61b042b2862b24ba21da220c62502ce05fc2a387690882196c2e486530d8a1794541417f82fe2c345d0817916d5237633085150851189632d86670cd21984329854b0a9e1892460d1bb0c65043e075810f015d20c6252913682ff20c45bf817f16152236432925088ab1154308844d230618ca273c4e709be0f7a445c36910e1220e310928a90571c3c1e78d748e130f3c460460d8e1237b20b9cb89175205cc61644338866183482e46eb911a1baa414c883032a063c65d41719a96313c0b88d3e8dfb1c3c0c590611b55143e445830e813302640b242c9a316410c1648f76857b0c2c28781e4848b0af46408195033a20ac12242bd857a1bf4414474d91ba237c3a68d4881db17dc307875701da2d320b7cddb1a5a05bc6d248df8326063c69e48dd9b8a35840c58d988193032493280c691b716d431a48d9804207223e2c7c5188605e468044c1992e37d40b88db2882b193c26040b9817210520b4c16900d6021c1ed803691af0d5c3eb48d59b86365c0b88c7491a7088c79148d19c86346c0c08c749197232c72c48cf843a3f42465cc7d03023492463cd9f1a4a05dc72c456f83da04cc2b7425f84be388c706826719a510ce219888f8b9e2ad2219c6350bee10cc89c82548f1335140b88c528e1336ac0b88c8e838b16340e246fd82fe05f461c4139828204e468f44ed8dfa1c2224cc78924ed0136276804d093105d663c81751b351e8e098856e8b4f1e8c2d347098e12223c09a8cf6918b124c8b48f489187230c6f383cb1bb9230e1e783c91bbd21f609f887c91830f141e58e6a917f37146cc816f1a3922ee45d8d090276372a45dc13f026e347a45cc493248e4812213c3cf0605043e075810f084d05d60ba8d20916f052c74b4415882a12f245ac31b0d121f3a459c67121b922b64568a1e916302cc93280b490b7216c71948638c221e2c6648862915b0284557402980520ee2267c2c1099d1f8e35287e2885f120c2fa842e83c30eb420087d9087e3f3c0f048ab854a184c92e47e78fce41048158a048a7719fc29d48019ba231f40b88d9e8b87321473281811a59118630880af22761182260c65d0981133e74584cf206500ee7cd83630076200478c85c2914b49d4451c76120812286344921090a71dd442947d58faa3e347ea44258d1e109244ec707101a4102428c53110a11706767835f0b8248a22e1c3350b85133e09184ce911746fc18a44298cb6222a0c3c111030d108605a8ee30842109c20a85f5011e10a244dc22324791d7e36d875e9133184c44ac2a520b91f5e69287d71ba1224e80a921723a11ac6195835a8c2f185c71b46ab8d621aac631816f188919463288db090f721d41ab48119022396205dc03f0175177616090d28a7714ec86b45cd8b9a175431644618bba118216bc2d71f2d1c9633b923a87374ac49284221844239841cd467390f61c946eb42c38ce60b0a447c6fd0e123432446c1ed03ee38320dac1b50781222e32986690cce189242ec85d19ba359c0cb8da090bb217465b819919551dce0da9262861b0c346f940858106021462047278c2216ac39346d78dae1dcc8cb46d78c2211848cb85ab0dad21ee392887a911312f41ee8fee889304d409d814119f1103e2078023089121fe43f818f254921fe6d1819519711c9643f87251a85221635e86b70cd9220e6c58cc70336376a440d22b1c3d21fe0c7818b1ad1215e73381931af9064666f8d690322375a055c08b01551dce1ed8cfe848b215c3b98dd482070914081487d826a21f21cbc397130510860768421233921f60a08d4688433f44210487b9b1206646a844bb8cba12ea43cc64f22e521de076907290eb1a1483e48739d4e0eca426c5ef109921c6338901a8d030ae419286810d3648ba196c5f31f1d0cae196832a90df195432e86c090db1714360457b8d0a12fa1e6c57b1ef507d60fa83cc8437086c015486b8cee433a434ccc5033a3542433c5f71ed921962e685d50c65218e3c580b3233a023c230417b9a6e32540bd8df290c336c464a81751a6d0af615e8cc28f9f0d9c3e790148a6b0b0429a830e90bf183c82e415582aa3b6a29ac15520f640d429a823490bb066c0ce8d4090b7399c1be8e4490af215c0c9819119b9215e6b38195195510ce2fa843285530ab41ad42a7854e0aa403e42ad85560ab403e48558bea4852429c35f24b110ce219863286570cac03e48519eae3d64371484fa0561d84542484d8bce))) (q (q (ReplayFast.packedGroup 6 0xd6c6e58dc91b8e22ec0c3c0d90845047e263852b0a7a36dc0c3818903ea226491f811f149a2b3c48f891b155a2bc41b380bd07d61a240d387f90df61f3c4618ded01be0a7418f8302823f056c117868908aa4694383881b202a047a117c15b15b23fd452a41f583ea28745678aad15e2181c1f58689034e0da476084411bb64a4c54641f582b607d48d282298e0e206c877815b145208ec55b41f582b6283411d8a9c831306240fa88a5109e2aaa0facacd03ea2a620c4c18910a210b454d41898d1219c475086ec830f14f40c3818915ba2bd41df87c10e8a0e1444c8a58831314f41148345075e2abc0d390411bd6378c40684070e7631a40c48185227604440ab8de509ca08ba1d7c89d077d0d165798ab9077e17b4383880d097108a656d86710689061e6db853d01ea061c3388345075e17b41f586e71016200c4068f830e760efc4568a1f045247f41eb913b23862a3c95c8a4e88ab2b3c54e8a4302b60fb480290148883405440c8ea315d110b65668ad302b612121ebcea315d50ebe5578a070a320efa1a2cad1085a2a7a0c3caf314562c1455c83bf02b6135c05087c10cde1cf40c3871085c30d74957422582b60ffa0b8d13b016602d400f8071025611b2040d0cb0ae500ce2b185450c2200cc2fb905d112a02040b3854500120dec0eb82250f321aac1eb90cd08aa05c45bb818b172d089645f90cd0e99020600485450c22417415585f70db6087477c84550102071c86687968103432c04c905f020a07341298fe3098900ce019816706b2367c3eb8dd1219a062c6b24033810200cc1ad87d711622002019c0810ac6417c1a280328137056c112403380121b6c2a2843501361f7430690cd05c20b7443e87970e1e20ac01988d508aa115c39c84710f3e3cec8ae84fd09823e7431387890902010437e4345a27602d4038812b0f2d08a645681a718d1026e00482bb0d0a1b6c11483c706920d141ef8831111e026c32f432995722bcc1948a2a8477069c81d4081a36202041ad8069219a03fc82187ee8103158c2a290cb0c22417c82180810ea108961ff87071036047c1b8845b202a1a24572411fa1de295207ac4411575020682182bb23623d4486583af0c6a03d4950914d0b5e144408f8081044a3f8c3b7823a875f002482182bb0d0a432c36d9263093e13141d78201044912e63738fd50ce22bea24fc00905761a1436d8fe3010220c486143ff8a4a0ffc1f68aa6811f070c0478699176249fc33f849308f309fc88543d786f6075c1eb90cd0d55110657a8a2d0653069c0ad903a811f00242b181c30cfe15142208167203a0d5c34d8bb124fe16c419482d522561b2c1e3866b227602cc0478726888300242b185450c2219fc294901d0d36435c5d8927f092a125c2d8832907720b541ad91af045214ec048875084770ebc11d442d82b6135a214c9bf1fb226ca202c5410a7e101220fcf150cee278a202c9b124c226ca1e8c15b17be469429283ed152d0efe0ad8bdf234a14941f68a9f0a7a2aa219dcb05156e0fb429287070676206c54986f920262bfc14b8a54816f03fc08280b6876f00240d980c90f2d0ebe86684c509660e6e07f9042862b058476e863f09ad0b9637682c78e0e40ba149c67f0db21a5437785fb04ff00240a68fb1110908e64ef89bd04722752130c4ed0e1e35d434187af0e56098408b907f103d09866888d07031633f212cc9f3049326fc4eb89e11e2a19dc4f340e59d6a0024072827e847708bc0b39045208601a419f84c4845f1f7489d87968417059c46b41f58bda222a0e7c7970f4212ca0e3c7d70f321f720d4c689252105fe0bf887f1b12066c662417f90fe375a0b7c0090fba05b489d913f0f2d05b63ee816f227603320b4c009227d050e0b48d2a819b0d7441440bf87a211ca05bc505118902b61cd8cfe815317dc163409b84761dca03dc1370151019e069849e80cb0f14386401d839e1e32000c18100010026004801d0a9a30c200ec0bf001200742e885c9038e18ca01fc40508e5002600480b6801f47fc18a400997fe003c03d862b0aa60074033816d1b1a155c13092bd0a92002401a85c916d2019401f8ba3185e2edc0d481f480f7003c0338bff0aae026c29c807b0ed9026e5ff841f003e44943b64067801e154c033400f801e151c618400f8cb6199c2b5856d015a152c0a180cd028a019c007847912ba20bc27582e5076d003e00781450bb2176c84b809a819b019c5ff801d019a0eba0a1c0ad2586019a056c0ad17fd03360b6906a815b05fc00e8563015a019c1d792bd02da09841058587019a41ac0a19029098e139401f8009006a308c5dd898117d9082e00e80ad00ce0ebc0b6856320d617642ed800f0136039495f9283018d05b6105846880f70b7403d40ad8a6e17442e487990c65007628a8661085205b428a801c807f00fc3f0829280f7176c2e4889f110d007632d86530d8a0924056814d08ce007432d85c90ad6194c36085990c56083c53b84830b7e211c457883b106e20cc34983ad07d601ea056c65b0ca61b142e480ad04924394117825900120e742ec842d003a0efc5fb8b13175e11044db89670376000a220c441172508be124822f0ac909863348261173d00fe022803f166105fe00483c907963052056c65b0ca61b142b283af049214e4056865b0ca61b0410782dd1ef6) (ReplayFast.packedGroup 6 0x6ac10540ad801200cc25a84a321b6026a054c613231d028625184b501da151204dc5630136059c01984b7014222641bd816c81430d641e380b32386008c85686348137002401984a3096a043c0408ec5001212d425184b70db614ac2a28611014202b444c80a920ba026c3368299149a1a1c30487f8815b00242a286db1d6e15f40b790cb1ea242b431a80ad24c613841648237062e05741588af082bb08a411240a18012184436d839d0a5605c455d80a10be228b2087c009006612d42518ec5001200cc25a84a3096e1b6c29585450c22043c040815d02e317dc10e8b690bc60fdc856415d86520ebc0fa408180120204019410f834e0da40b78ddb1fc63742050cabb15ea28b41df83ed014103b600486991a56080404a84f08143028478f40bb8012020625a84a321ad00ce0198ea90c1e158c2a080ed0102277c4ea89cb091e1fd437f8987255226b2040c0ed0066158c2a0860f1d5202044da89b31362123c3fa86ff12f24aa44cf408181da00cc2b185411d5214ac2f68081021e43040c281710e160d7405d889902ba274c4d58629130902ee05d90410ce2200c78a8793134506162f689a513ba410440187f50b8225fa0b8c10f0bda1fd40c4815d8ce21dc486f8f171016191c4d1845112f9043e08989c8817725bc38189aa8103158c2a08ea90cfe1bbc05d85290b32123404089db139e270c4ec87d50ff902062f68f070e0e203480e808081db00cc0b880090ac615043078ea90db243040b3810f01da1a840ae8801094a21ea087c00902ce183c36c83591002043c05780b3030a381c03a802304561c2a0c2c0090c1e1b6408780af00ea01cc46d41718066183c05d84a5218205760b387d7038e41741ac40bb85261b2a04ed1b102e1023e87789e8807714ac1bf808f013a26d44cf81610075027629585ed10e1023e4dd89dd023e17b41b490d91e6a02ea019c0330ac5022e12c81850ce2060c78d88031f063a4493a81130ce217b478d887110060d9c74883b308061be40454033806614ac04e808f098e124c29e815d13e626f44ef89ef13960fb4344823b135a1b6c87783691032205c8d48fdb08021f342488157049225c444c8e93130e266c1db8ff720120c6c93d8e9b0e220f3c1d48599146e193c278863523fe346a124d0ef10323c4c15b903d130d08ee8ee92a7087505760ae819f045f047c1bf8871207217b440a89b5133e3ab47c69022833f27c44df89e109c626ba0aec4c7033e047c0ae889907660d9c927887082bb19c4344815d0b3a1b9a0cfc9f1137e27844e686710bda0fb486f86e70c86192c248880b1012200c78984010ece1f347c1852502ae067c44c8e93076626747fb831b1d360b4c1e78a36833f055c4b982b7207a26220c4c9bb13ba27244d5898513d217b42b487fa811f14ac019809d011e27cc4de89df13de27540d4848f07da1484383881b2072405430a8363130e27ac3f189ac811f14ac019809d011e0446088837f030a21c42f68182830b26ec4ee841f13a5060e21489b482bb17bc2f68966823f26ec4ee8f651391044e4e189c11e2e26c2047c52b006602742a281110352493c04786e510063a4480a8403076504464f889bf13c23c5c4eb40f59376277478489d281773d8443889e8813b19fc0e1809d09261a648858d2b04fe01aa04ec09d0cfe14a405d89f315ee26f44ef89e513d627544d6848f07da17a430085210f7a1c1c9198717130e22644b840bb813a19fc04fc529013d02de1b39002813f493c12486e510063a4476786f908de26a204ec009038619fc04e84930d32442c86a8d2a813b19fc294809d13e626f44ef89eb13aa0fb424785210e0e206c37c409d8cfe14a4047d24f04921b947c688150df23e3c4e8408b93a2276c78489b881033f54373867913290166345831d0b421aba019c059011e00cc08f852b0102069c1b4808b013a3f940ac8a8d0db62a2c004831b02c629ba04ec15b1fc9022e578815b067502060d388c3010241047ea902b156502061b481a70926200c406880f1f063a4439f873b1d761bb45428f6123460e2c14c81f701022284957831f0d4e3d24091808b02b2027486c8a4108622a1a04ec00914d60f7c4d4408b830a02ec0cf4081959a436457640598012023c019811f0a56124c07a805915ea2bcc5579041101a203c39d8ebb0d4e02040ab91f7151e087416083df06960b84538408195ea069c0c28183013a04446e387110d0a29c41ab8aeb255e076c1b28aef052e293a02cc08f0066047c295815b00b2020455d81a71b1237846f480b702ca101c0458c668103056c0d388c301022a7c55c889d234902060d3815b098e40ac4058809100620343c787670f9a3e0c39d815d238a46948f581850c7a190c3258adb11ea044404f87110d0a299456a831b1d36044c16881bd06050166004815b0a56023c019811f0926184486c808100b22aec0d38d7f1b0a360c2038c55227611843cc919700ea01cc2da4059886a056c26381a71186361c6c28d8303122ae402c90410f3e203479d873b09fa04ec8f541899f9a40aa07ac18901e9020605b808083131f9c401880d1f061cec0fa815b234a06245079295153d06260fa87e7101a1cec431818883eb1f9c406873b15e622b450f867123fa477c0d38a8f149e47b40c24189886a131c0ad81a723d6061408887110d0a)) (q (ReplayFast.packedGroup 6 0x2e62fa83f10c222fbc149824d0bfd026e0cf84830bf2062429b819f01721e542d88483085e2194077809a833f067c0318061035902e605c819f8a2a0a0a0c4c515006700cc2b240b98f2a16c4074809b0a2a14dc0c480b924ba183c5f784830ab60bb42a2418981d2070c45581888173145434d87950cfe18840e1901d0d8a067c95a824d047e0cec05c4389a3ee2a3a1b5c03b0abd0d3e69383be866b152c2a380a0861b22cc6dd42a9887a100494642919d9e05841b0833507c10a2e10b834f0c7618fc1c4885284d31b6c0b141bf837e42d455341bf84d22aa414586dd0fea06fa145c26921822aa2136c03b0ac909a64d98aa310b2200c7c186ed1541096601d855c84730d947bc41bf950228ec5538aa30bce08e455282cd037e2aa211cc5e7042e114c4018ecf0e0a2a820dfc7f5147606fc54b88c91542068c8608a8083470fbc30580bd2042085c1b5816104da11dc3ba8777197a036c78984010e86124413890091fee068c0f583c30f4508be34c867f0926057210fc48f07c1070685d821f12fa42c44bf8f1512f242c485d8977045e262430782390dc2203c75d88090f9a0d8410f897d24ba438c14c8599070e0e2c18b81a50bf60a0c4c284f7038108e626e90ba845f42ec10f897d0c6e3e3a10fc97f043e3aa44c4421f8f7225da10dc80501b243e4639417b843e086a045c08b00761a842a38eb2822347dc4d7815b151d022e045803a813b223c148408d8d4a0c42045c1430a8e14dc28981110a2e12b424e852b01161b6c255808d013a08748d582ad244205a489d8848813b0274034408d8286151c2a985370a26044436e8517011a0aa431a913310690236295808b09561274256822f02f61dec17c91ab011a16a20bdc34d013a05ea045c6dd0115044625685370a8e050c29581670ca20442107c547007508161868db0830716ac34b8bb0821f122c244810e8287145401d411f817a09a207ac899016708647008eca813f17bc2f68a02807714e401d406b80e608147bf403b807600cc2a490b2807701ac01d80a113bd01ae04f8033090611ec245803b01421524295806b136a27844e189dd0bda1a243388fd72445027e05980330076120c23d852b013e273c4f089c30d2203d440a922282273c2c1458384816702cc019410f8b1e1b2205bc0e71e4d00ee019854908ce14ac050803b13e6122c23d848313960fbc30380b700d627bc93a8df3103220542008f55087a063408740b793e6272c303823880770284019854908ce14ac245848908f6120c089849300d6050c08f803b0ce21a242958ff902ae40f41d9924f016d050e263852b137e27344f885ed07da19c478d880b10061e3c7c1840d1d7e3a0c619852509220f2c0ab8a37104e06cc69b411384b2044c04d811e80d701ac695820f0285044e0c18f650225002600484e688430024441441f801222da17fc00905fd105e004875e880b002421043ff80122212126c00904990fae004886687bf002443a42d980120b621ebc00910590efe0049140876f002437943af80121d5a1d4c0090fe108f6004823c870b0024326434580121aca025c009009506ce00481b28677002420b4201801208020b1c00902c50ca6004848684a30024128431f80124a1a0afc00902bd02be00480ae862b002489a42e18012431a169c00923010b260048f5e8567002484e421980120862144c00905110ac60049188853b00241ef42938012447a13fc009088909d6004827484c30024895410b8012042a124c009226d08ee0049018820f0024083423380122582117c0091d6d08ae004909e8453002480541ab801206aa112c009095d082e0048ec483eb002482b41c780122f32080c0090201067e00488128313002440341858012162a0b8c0091e7105be00485e282bb002433640b38916122404d40ad81220cf2050c033013f1524411409b8b1e18e2047c009219100ce29b8032809b04a40264081914643ba019c00901021b6401984b7094612d4047853f0d3e02b489f8f48811f00cc040809b011e027c2b185410142277c4ea89ad1396123c95487f5130d028625a84a30a5602844e789b3062a268a050c5410b96183c1198541014202cc4da889d080902ce2a08f17030a270a050c7f50311027e00480810bf61b6401984b50ac6080404784b70136059c3548260811f00cc25a84a30102002486d4081813600cc29584a30102023c04f80a1016600ec4de89df13de26b41f6868906c647747ed40b38a5627cc4df89e113e226bc2f6867111521b9a050c52b0a7a028411789df13de26b44e58689047502860cf89f2813f023c040809b0a5602cc08889bd13be27544f789ad091e0d8c7838ecd2071023e019808f0ac614f40e180a0811f020404d852b011e027c4de89df13aa26b42478f070f821c1c4fc881b0d2240744cd82b306c642da04fc033013612d4040852b013d023e4f989bf0bda27844eb852b21563c22040c009006612d4251809b0a56023c0408ec50166057411c816d8c1202ea0aec0b3035203d440a86f706ce02ee81e83b2811f00240ab8033096a128c04d852b01763b1400480b302ba205437c8eb70d4a023a0aec0b31eaa03d41ff89de81eb3e347aa80f5030619c478d410f93be46944e540b393ae27cc4df89e11e2e27c2056c7630a8622e204dc009013600cc25184b7015a) (ReplayFast.packedGroup 6 0x181c05e82a8814f02c40538a7a816329b40588a5b0522200c42c8a7281873c2429684fe8163029c53d8999218229f403f8a6c814f07742f240a38a96083a03fc53105c901ee3fa81c080c727743dc89f080c326ac3dc89dc80af376c3cd8da480931ef440c8ec28087124c353815c806b28c437040298bce114a00dc64f09750066024806300c2006c00c81ad02ca1e5a011c0f902fa343a005c3db038a1634014400180460004717813b00f63462000c023001636fc09e8e1d0002356c09b8d1917c20c52011c0c30046002c71740238002356c5f0802303663462011c0c3004600d427b80430ab603c477840438002356c01180351c6200c45f08551040238b41e780a31b2a05dc8ca80fb22261ca4395807f098e1d3c63982f721c2009417d8e0d0086015c87d87a703d238d41e08dfc80af38345f080570436201412e828f20da456c1f381d904a237f40da87be8147154471680011ab6008c3b780a30a7a02c2011c0351c6213dc0008d5b004646546ca80c312ba029c2a8853d014638b4058d1771009029e01a824d0ab5028e0008d5b12ba131c0a28105006a38c42a8916b0a7a38b48bb86b908460ff420480fc8047030c70e802318e61ccc3da915d1c6a1cbc3a580011ab6051407480a3014e0f942de820303ce08247068dfd00860b3c88290511c4a08b420e80b0814f028c0008d5b1c3a008c63987330f6a1cbc0188be11c5a0f3c27e84c721c2029c0278f870dd61204182835506120612053cbe10455028e0118c7317c20934716822b1009008e03f80011ab6008c6df8145037101fe39987b50e5e1c7c27b80351c6200046ad8e2d0aca0f3c204814509fa132c2638746806b00d47178555018500d60008d5b009213dc01a803a80f7000403d8d5a8003030c01a824d1c5a2f8400088050fee028a000c24d000238c40058e2f0ab6029c71681351b2a048c5f0874900fe1024051407f879e13f43d7871b084610d4836907118e601fc052c1790149029e71683cf1b2a029c63987f702f2020c20480a50e461e9423940a7899238a4091915b0e91002e2a78e32800300d4718824d1c5a002c66980011c4a029c68c84b1094e38bc062913118e61024033857d1c51029e01a8e31049a38b40058cd3025e03e40a3400b849a38b45f080e3045645dc63984351f221fdc68c812f01f2002c71483c3022a10240c0846b2402045a005d17708ae38ca000c0a71a3203e4097824d1c5a2f840ca800b045631cc00081159c6200d62a58e328017093471680a71a3204bc07c8195022a0f2401a8041100a11ac02e879f0f3a079c3968783107e0e841cf82cb037a002c6fe90890261065621a917719a638cc2a58e31028f04ac098cc73033e3b92095c181207e459a053c24d1c5a04541ce8041029603fc93486851c66152c2a782951c5e3ed489890cb092a04d48218c7319a620140338e29014e10d447b83b4814f0f2401a846b00ba1e7c3ce81e70f061c6c1d080a7037608b40e58dfc822b0ff420380fda45a31ca062c3a924d1030e0118dbe8183111c2e54023834a008c3a087eb1fc6387a051c22b18e5022622b84d50b95008e71980c51c5e008c26384e51c5201ec68c803101460f14022813101120c0a051c0dd01aa033c7168c7317d6334a044c02309be03f45f080891c3a1bac2408355024e08ca044c02309be2f840a3820105f60bcc3428e0d03de38d41ff913280f72f840d9402d81f628da011c0231c5a00b422690ff0fea1512016c0c51c5e008c716807b219a03f409581471a32013c66980cf032a388c18286eb005901ee1e583c51c4a38a41c9906e805b3874018813100573e1c397807b0e25008e07e812b028e00ac011802d19a606340ca8d950112388a016c0dd028e433468c803100e204c40d280c3086a115c016830500bd00b671486eb1c9900ae07e812b00e201240168e23031e06546ca8cd3012244247c981df005500b60628e2f079e037407e812b028e38748668d19006201c403b804902620c1470686eb00861c5428d8f870ea61c74397802d19a606346ca8089834a3f8c703402d9a3204c406080210112024463987e51b2a028c0168115045a37f416581c881830304015825d035d03f60628e2f0262069400f80fd020a1bd46ca818d031e334c71182ed04da113422b8e2d1c520f3c02282f7060e387407e8d19021203dc0128be107be43ec0f381cd090109b60828d95031a334c0d2801f018a030c073804904d9031609881a505260ad47198e231c3a447488a84d91b2a009c00f80f701fa0c140c68d190dea38343758cd300860bb4189906d018644f463980e71c5238b41e18547018a10247184313889a115c7168e290786130a176c0cb01ba030c2268e2c856b0a4c17b8e228527063c6ca911d1c6504c65f0813f027a04c409b8e2f1c3a356c18a8d18833f067c716824d8aa238ca0cfc077028a054c0a58151025a03a47178d19079e201470e8d5b023237f4126819f07fa41cc3a4424d907e0b2c70f8ee9049e23620cfc3cf0e5e1e1c239411981f20c4c16781188313049c353850b09dd043e15a8cac81db122c5a640878a1a021c364810f02a203b48dd8634821f14340438699117a1954448826d01db143434c8087117a1954448810e810f1a64286809b038619fc93f84930312025407680868313124c33f869908f1)))) (q (q (q (ReplayFast.packedGroup 6 0x374401f8e39243a07dc0f683db1c3e38441cc800b04e6108201fc05b03ce05440228e5d03f2387c07783d50aa2152c7288e55007e3962022c151000635940068d2501f204bc0e983db1caa091c0d78cdb18fa04ac2a58e58800b06940118e57000635942648e531cb61fbc0c5819308ae367c72780051ec5008e0348dd1006e000c6b2800d1a4a01043f7818b0326367c7278e5b09c2151c0008e5900ce008c0348dd1000635940c58d9f008a395472d87ef07860f2472980891ca101a62a78e5a80cf07ac0fb8e1105ea38e202ac22b00d1011600187ef2332396a006c045001a014672a85511cb5003602280031aca00346cf805101c6065c66d40058f420a1c0028000801b0034028cf91008900360228e5b00aa39649348685001a01d406580ef01c603a40008cdb18fa00bc204854f000635940208e57026a0f3c0338e5314ce0ee41da843500a2017202ac08300890036022800d0a0a015493486851f6a020e2a58e5a80ab396c6cf800d1ca2141472b83cb0006359409a84c7008a13f402a87af18fa1c6c041400d8962396c0018d651cae04d426380450082015463e802f0aa239541e780d9084e13f400687af07621c6c000808303e2367c3e58e048107020c2a8854b1caa396420480d9014901560018d65180208ac66d91310f6d01460fc81eb1cba163470840459cb6374401b820f1cb2014463e80450962153472886c71caa0f243c2879d08e501166e880031aca159402a9199008903060608e5080ab000c3f740519ba2000c6b29131008b062c6cf403781aa036c63e402d8f86367a002c1eb1c21000e72d80030a9e000c002802d18fa03642a88e54805b00140018c010456154466d80d31ca9001672b8c01000a31f40d980511b3e349407d802d1c72050401b80551ca601141e290fb03ee07cc70f81031c0901560288d9f01f6000c074802d1c72050401b814522b6038402790fb03ce07ec2888e5c800b00b471c8e570282014401b8d9f000605140028e5309ca03848b590cd004e03dc692906f1caa046c2038e51059e003487d4005805a38e472b8141078a00bc02280051f0e1cbc0288d9f180241dc0d98d24800b01446cf8083006e00b471c8003028a07dc0fd800d1c3e397400281951ca90146001895d020a411463e8c0106521394729802d1c72447409c8e57098e152c72c85511caa102415f8186805b3004100865705ee00b401b810502ce012e04b8342806f000c60081b30a96231a016c02d19b6000c0a282f71c9e0bec7088267038246ec146402d800600ae0a29096800b0e4472840039ba2001401b802d1ca600146e880cf047e38e409e804b1cae038402a8457220e103c83690cd1ca2395463e802b00a2000a02ac02d1ca6012c72b80e11ba20014067804f219a00aa025c02d1ca644746cf83d9000a37440c69115055a336a016cdd1009644746cf802d1c7206340c7911519b6393c00f805507060002016c04b223a367c0168dd0809700148668e57078a37440228005019e00ac01bc76f1b3e00b60c78036805734940158e56801b38e40f9800c805737440188e39027e00ac71c81ed1c220c1419b8e4e801b012c7024005801a037426c84e51ca63744067823f1c72349472b83c51ba204fc2638004801b003401688431b3d00b606e8d2509b2395c2728e53078a131c11f802c806f0bdc727400d847e374406784c709b2139472980451cae0f1406e803b18fa34940188dd11cae04fc72c8a37060600340f3856505ee394401b888081bb30040d940cf81ba03540678e5518fa2fac66d423f980206cc3eb884300d103861e782cb20de395206dcc0101ba036c0678e551c3e336c89d878b0bfa104c11f827f04ea0382025ce39180207b40fb81fb1c22387c0258e5c859f011402791071ca50afe21a843722ee336a025d24900960afc08e8efa85970f141e58e530726394208dc73720ed03ce29b9052812b124c04a4005806213f451b87af0f6600143958f870632046a01bc3dd01e600da13cc27923150ad6097803100820f1416f42ad804e443a149c2931b7504060808f7a84a7154c12942a980761592153c6f106fd068e5428f11056d01ee15389d700f6268c15389d70d4220e477689c10346273a153c9a30f72273a129c5570075078e30c822306e6078c1fc41cda39e46ea035c21d04a646bc03581cc84df056c1374295897e083425e41e18c06479410881e085271d84877416b82b614c45ef410b821605aa148c2f508210a3e35383de84db19e42f68fc0837706ec46d425b8bae173c07381c684b30de40e040a38a96050a00cc0190145083e00c820e849b00641b54033803200ca122c01904b108ce00c833482f700640bd408b8032022a050c019014100ee00c803a828700640a141d38032074a10dc0192461082600c83cc8407006443641ef80320caa0f4c019054d077e00c82ac83bb006416a41d98032454a009c0190025071600c85c4837b006423f41bb803216fa0dac0190b5906be00c8700833f006412d4195803216920c2c0190b2505f600c858e82df006428e415d8032160a0a3c0190afd01f600c807c8277233c846413788ea1512098c7790eca0cfc12241238c1e05ba08ace83255639e207ec69124250276309809c808f333421b8e168033011c00c4095a10612f404a84ea818b334421b8e2a8163) (ReplayFast.packedGroup 6 0x7ac1e790368203180c1d687fd19ca3cac0ce88171f8503de00c859901ee275c07b8a4920622b8207bc439075a3aac52740db81e615a402680ef01c603ac2ab803f013a18d42cc8019234e0694070809b010e03dc52289cd158e2a7c56a86050d2617a41b28ad10da60f440ad83ed0f7a036c3ef87d904ca161207bc0f30d1e013407780e301d6155c01f809d0c6a1af404381c30d6e0d3c2d583bb0b32223c074809b01ee06fc4e08a3f157e224c80a85e9141220642fb8257244a1ec40db82db0af219ec52f40f780320452079c04d01de038c0758557007e027431a86bd010e070c35b834f0d5216ac00883bb019601cc00c91a702a2006c04d80f3022a2b02079c0f314a633ac57140f388161aa473b810f193603e409a80f3064a092410687090e260c842648e2703d63852079c369190500fe02680eb0aae03bc04380e301d201cc00c81c30c6a16ac17886bd0d6e0d3c447832505ea0b8c16b922514c60d2c1a9803e81d7013400d809b01d6122c07786350d7a0a52075c04d02a2006c0e28100809b0134154401b8386026c07582a90916122401d801a81d703ac33f81c301e6070c04d86b70c6a122c2448253003503ae33f814d01de03aa070c52b099a038407b803281c3038431c85150a56122c244862b04360406437806e81ef18e407085150cfe03bc0a880eb8d36080a070c6390a2a19fc29581c3013603ac07086b7052a03ce283841e81c318e428a852b0386026c070863481d718e428a852b0386026c2b280e18916122400dc1ef0cfe0a540a6826104120e9c00d404d891612240be40338a2a00ca012c01f004a1a9c02640dd86b2000a02ac53701ba25cc070860f0db24a0492e80eb00a9038630d853701ba25cc90d8971073a120c75c85990e31037630d809b12de03744b2900101bf42d44b840dd8a6e0374135896881bb181c4b790b512e2213473e40b981724762051c5eb10d50256348848f1f8a200c37285b70b723eb200ad0b5002a01261ab8002802b0054053809b014500560518049038202544c78015133a1a249118819102a1f647c680dd1336184c6dd8963054a499c2cc84310072174c4cb40dd81ba0b844c840dd932600544ce8689012a263c91188151eaa01240e083ef23da118a051c015133a264c04a898f131a3d940704049812a263c00a899d06ce01244cd8efd102a3e3442c8994809300544ce8095131e012429583510346258a024c015133a0d9c04a898f1326012477e8f13102a3d548d2815720960adc4b14095812a14e4051899101ba262c00a80950a5626744cd9207132e180421240a3812a028c04a80dd131603cc0538993091e14ac78380f701be266a07bc70710361eec3d48993091e00544ce86910cfa0d8c7b083e3132d03ce4c98015133a14ac7ec85391335037606e80e1a16a266a06ec6db012a006406e82811319037e04a852b132600544ce923b0cee265204ac0950362000a04ac0950c2200544ce90b5133603744c683f1059208a44c581c1059a179c4ca40dd802a26744c9852d01ba029c04389950e4a264206ec993002a2674344859e812b258c4c98015133a42d44cd80dd132e180404a80a70136021c4c684651321025685a899b0ce200544ce896308f642d44cd80dd132e18042b485ef1326037c4c6852d0ee23c5436f880b13220d7419c853d0a0a084410a8095048a262c934834681bf17d48d980f3074903760c180a701ba20547c68dba81bb00544ce920713223cf481c86090382264c00a899d0306029c78b898d07e20c7c15340a38a6e263200ac993002a4ab44c740159d52264485a899b086a028c05386711e2a2634346860f0a6e497487182990b3210e44cb869d002a1c2c4ca835d0bce037414191bb029612f41ce83a30b9615dc06c82770f9207440e0875d023d037627b8517061a077c4b140a38db2469c34a867f0146026c93f851502020a5206dcff308c503662cb91750b2903562fb8a7710be1512067c40303c503060998118817f037c05f40a5829e0bfa044c4a1082d020e2ef825a80eb124c0c44069858a0094082850e80cf1a5c24c405b86e6133a02acfd10809004e00981950ab5014632a86630cd619742498345061d0116327826280831f140ba403f9ac636740cc8e4a805b00b4616822a805b00b44124037889e0e1412d827e805b18c43f9402382b215c2002c0730d85000e0018005006e3742002c003000a336c0698050800b3004115800318fa036402840038046395c00680031aca300400280451cb61324729803f008201540068d2522b6149c016403f8046395c0018d650992394c72d84c7079e0f2c01f4041800a011426380230006396c0338cdb1cae35942648e53001a349409780310082300402d8e39023238140cb8d9f0a96232c916917106820ff42fe824100020ef477b81f70b961c4c728921d0cca0e3c8ba4067801a083c408405b9cb6001400680190fda232a022c005008a008c72b80031aca0034692812f09fa04943d640458046395c00683cf07960f4c1658e551ca2397485681d50832232a002c0050006359400687351a4900160118e57000635940068d2501f204bc02084c71cb6132472981170e5e001488d9105007f030472a4005800635940068d2501f204bc08b87330f6a1cbc3c380231cae13247298e5b098e300402d8503000a)) (q (ReplayFast.packedGroup 6 0x44014803b009e0044004855e809f0044014803b01f2013c2998aaf055204dc2af404f802200a401d81a71be100a628a8af3034e0044001804f1752287c0148fe31b160e241a68a710636370c17c82f705b2209c0c983f480532ea46ed836501ea293a008c05d000a327c008855502a600340ec854f035a232c07980e302ce257419f87551081004602e8ae100222bcc34680f90ce2327c0d280590b3200a452780cb143e36ec4048803101e1f34767873f1d7649ec3578a71062e034414c81e9071603740a2814b06ba0a5c782875922721052068c1a501a20df400040d18c26034481e8dd302ae3dd2068ca8f02221fa2065c029149e0174570801115e601642cc868d01f219c40d28923124e08b406588091006203c3e6873f1d761ab493d86af09f213ec538831d23ae2a3c088836107160a8c06881a0819700440658af280530174570801115e601642cc868d01f219c40d28239143e17dc01480f90ce22024401880f0f9a3b3c75d927b0d5e487c8e98a71062e2a3c14c834d1d2608743bd913104ad016607c8671034a032c401880f1d9e3aec02c8a4f06ca08e490f8ea5143e2a3c09a8a7080b3032c404876b15de01642cd8aea819703e4014c02915d501663b58aef0d1a03e433881a51e561f343fe80590d5a2b4427c84fb08f602a450f8dbb101a203c39d8ebb01960e2c1b08a8f0db6088c81e82b102ae2abc2998e8c8197287c568847b1246249c14c82a110aa140482488ad1915004634d8515002248e202ec05d0d0a124c0048163041614240888b8280bb002408a404f834e03e4116800301ba2ea409e804f15e619c411c8a4f207a0dcc02e80cb098a03c642183b6819708ac04887ff023a059202ec0191be5013e116800301ba04f436d82bb045e145409082a8803f009c00f8129058500367c885150a9e12b425880e301de03a407880cb00e600343638469219a12c4000804f1c8a07dc64a8d7d1ce23a040178133079219941b6805d071e39e421a913c83a336c46be819719e50716307810e829b03cc0d9814d185903ce07987f2836314543e3806e832b088c7e94125a16a0492019d0b50065013685a804c832742d4119418fa16a3cb2050d0b50141062e85a8780831342d468a4017a16a005a0c3d0b5068d060685a8a3282fb42d44f74179a16a2b920bbd0b513bd05d685a89d482c342d44d64159a16a27aa0a8d0b51395053e85a89bc828342d44f9413fa16a295208bd0b51609042e85a8a58820742d456e40f9a16a2bd2075d0b514fd036e85a89e481a742d41ab40c18f1a042c3b240319c9636740c78dce801342d429e8233006203042a78003216a059c06080d30012051407540d39fc6034c08180c5092621e425f40d38a12058c93440c180063f8c06083b70ffe0e6c26240c1a0da210c2624031a16a045c1198031005a0bf2018c1170a7a131c01892b701e6052c0a68493051e036a018d0b5046641b4027884b0f2e15442a780e90f563bc409f8dab1b2e351465d83cf01a64b0c0a080e9118e341c01880f9060603042b781f71b1e3644000824f241504fe0bb92c319fa065c6504117a16a14f411984e50226154408b813f03661b6c60d8b89182605340ad815920da3e14543413f827e044a079c0f31a0e060462e414d971205e458f413fa16a051426c84df0af603aa08bc113028a30b40d98ee50fe5044e0b9811681bb42d406e4049a16a0122083c1072379015602a8966806f00dc089413da16a0d6a09cc47b16d249c442240138ac2156c43285cd02a6004a09ac34d000504be42b8df2825b058410f880308a616ec2dc8cbc82570d8410f848f1fc2200c8e4412583661dbc11b4021a28e00840e5412389a60a3a090c24d08f6151208fc0191d65046e115879682330da408c837f023e0c944f8835d034a0c5c19991d7207a046c4f9897322ee19c47e4880f1d760e3414c92b8823f0d741bf811923aa40f4193811b22ee234c00d80ef02dd046e0a8861f23763bc40718ec882330d940e040cd851a097c0e04057819a015a003c3cb000d045e0d983f4822b01d407b410f83be4172062c1510189040e3428fea80f301e46468551192901e60818c9302a6323c08781970296310462591950e661ed464a814502a604b403c83cf09fa131c123852e821f051462941018d9a0404826410380323252080c27d0bee0b4a07bd0b501d7036c64f8005035e03148dd80eb11a2006472240eb81d6000407b8019000613a442d40f7919613a41be85c281d703ac43080190fe603ce0bc8177189503ae6838c5d03021fcc00c886081b7327c090802700a649a40d680f101c6032c00281af018a46ec06d804f00021eac6a28d9718ba04cc0fb802f1b6200642a78daf1b5610241e78065084e01748af8da681b7036c0cb80eb003233ca075c05305fa05e462040db80a6036c6bc817918a5036e00c8d7c818b001419791bb035a03c400d883d0c69027615c82ea809b295c5278a3d14923c5c52c40478db2048a01fc63900370134008c01b0136021c008847b1de203bc07186350dae1af400c8294802301340a88011038a1e52008c0f3009a03bc07180eb0aae00fc04e86350d7a021c0e186b7069e1aa42d580110776032c00c91a70036038406d840b0b32006473b810f193604d407b81010206031415a81eb008d040e7138e751c2a) (ReplayFast.packedGroup 6 0xd401ec4c50456410c07f87fe806b007c160821d06961b6c082809907d500a6012800f058208741a58029223202842af4029825e0096008825d001e04d48ea800501ee051401a401f826a0874160834b0022007c860800f004a097401491d5000a257401ac227057900a601281a70c12027c3fc87cf05320c5c0458380804b0b0412e80cb004a002419e401f858200440078135003e00940d383651bb5009635391d501ee049c187401f80224304012810306ca007a012c011001e430409a8365003e2b6c5638a65255e1dfc7aa816b0051007e160825d019602f467040118022003c09a801f004a0604317813e804b003c008807f003e04d41b48a4b0efa28ba00fc01f008a3b2a00fc3691ccd004600782c1043a0d2c0ab90c1026a004400f8035004a03ac08b831b034e37cc8ea8e44804b003c8608011043a04d405385310dc6200c7c182c10696055c8d28297004a2b6c56b8a6503b62b52012c00f2182004409a80a70a621b8c4018f8302d620243e682970db6009453480f915c60c6c34586af0166166405440258c3e1b6c10e82c1069602cc0124035946a042c52b81290a621b8c4018f83234a05ac5228a49248a294c0ed8a50803f087400780092182022c36d804505623b2c026400f80f6056c00c90c1058208741a58eb1026a1b6c007926923aa153c2a88c9f000a00f42fe91b902ca007c06180350a8900f67a88fee801f131402b81050552026400785450ede112c11e805e801f1314082816500ae0aa402980191ea21a9c09384df07ae22240de803d03fe003a01ec0cd03fa00f203dc15b00320b0410e834b218204d4048915701ca15148bb807a81cb056c160821d0696410c08280ff0122455c36d80191ea204d412885fd01ca153c64f8fee81cb159429a924b08b10116160821d0696410c86586db0bee011412880e482b70b0410e834b026a056c8ea816100560c2c13c885a82c3056c09a91d501120b9c42d415b867a0b0410e834b01220594082812e81cb17542fb86db045604d410e83fb01ca09546659266808b087436d83eb0432032a007c64f001e01120aac5130a2e077a0a3c2af10d104de0a280f68267399c0cd8cf2818f054c07b408b8012151201cc82700321e5c259808701160bd483d81cf0072031a096c31b0ece1f3416886451d3504ae09e8ea6814f19c433c80a6825319d43388180803f1a9c00f41118a5a40943838f0680ab02f4894805519dd034e00c87fe818704140868659061621e47d2409f8d121a4408a409d8726106a03dc6a70ac201ec154408b88f614f42b04057898a447402b40899cce33cc0ce8d7c801b000c28a800d0aaa054c0028469065e0d3402389ed02ce03ca040d22706ea011a006c089001a081c0a9832f05b6000a006c5050112003404582ef05f215542ac815323763bc48ea80dd013a03a419886db06e60cfc215822501e60202045c08b01de144c0da408b81160c8c02e408b8ab218d40cf800d0a9e155404587551d09022e913854f0232399a044c32500b902167478290810313d40004063a06a29dc23d814702aa0aa202ac1a50115006e315801b0b6616c404d81c30a2a00cc8bf80ef11363e4421083950d95006e35f801a806b1b6c75382b30279009635386e909360414012829d0a69008e0408063006a25cc01a8369004601542f6852d01863cd443881151ec2060c50a408192d600d60318081004600d40148a17091e056c2918707101a3f5430d403586d2409401a87070dda28447c7809b102a027c93940818a6200440118a111f1e20547c688590c3500d604082e51435008e249805d0d0a1a9c0b1820b00da142401a802316e901b6036862280f7136429a406d853a04f2031d22706ea0372030c2bb0db61a1480e869b064a0224083806d0621011e0308035010a018c0a88177008e489c24792a904b1018e9568061806a050404287b902ed00d601a80438a0e012201ac063006a021480087b913b100d600180d300c20ae4342803502ce04445c48042806b01840428063006a2734338807b0256278201ac0dd006a04862fb82a514ed018e042806300c31fd401ac061006a011e754807a806b0184956808503820d7c06e800301a606ac2468495092e05ec01a85e713c604b44ec4035806a272414589dc806b0d7c10b86d50ce204b422980351386202c32485f7008e182c8ed4061810a070403089f113ce179c08891e880c30704030808506be228440a80850f723e3442c89d8810b0214090901d0091048628a8085810a4ab44d789ab0d1205847ee88151f1a0482042c9ab134202144d78689244604a44d3408582c226ac3388ea9010a01ec4cf8f15134904a640a8f8d10b20582090c859134d021604292ad1341021624185f501ba22ac0e0860f24ba3aa475c86d9086a0a24001843501ba08b403d86d907fa08f40c783f322ea059c05e8ce7197633a462083ab010a40b208ec96b01be14b402a411593a60454573811d01f22b0c0bc885115bd0476523811515ce05e48098f2515bd04560bc87f5148e42cc2a08ac315be14c481840f981f204545738179023a06fc2998adf058e09ba08ec2230db60ac208ac377244d03e654480f915ce150454480f90c3a2b9a07cc36f02f10346236833f1041032e0ca8f630695017609e800280b30dcc0e0404f85820122014c9e10023))) (q (q (ReplayFast.packedGroup 6 0x147c0c2814b1fdd00be00d8177005e003c0a8808724f205d2017c0e1001d008e00d8177001e038400d800f234e0504043809b02ea053c348848f1e0e1ef438387d9103640540e08591024216642d581510ffa056200dc0470046003c070809b0bee00bc01f8a7700362da2017c6db06e603d2011c02f0076011c02681a91fba008c01c8f35102a3e3440b87a91032011411186130bde1b6c3678dbb1f9204544dd863d063e0ac402d837307d227240f089e8807300e401d404d804600bc01d80e1009a0cb44e7404d81c2026c01d8095005e00ec0df836902223cd43218fdc808b008c017803b038218241b8804501360384026804f0c8206fa027c03b0be60a7a026c02f0076273c4ec86910cee483201fc03b03820dc401786f10a8a00fc000869102ae3d8c22d80551385011601d8023052600bc01d81a90c12008c05189e2807f00bc01d89cf037e3d944e0403985262772017c03b008e021c007802f007e1a2434789e9052e481c01c81c0807f011c043800f005e00ec7ee8047102a3e347318269002900ee01d8047026a00bc00b803b008e00fc4f886711f92011400b8047007600fc4f886db10063e0c4eb89e11e2e26fc29b80b9139a15141f784d1000101160238269007500fe04380608077017400b8047001e005433c803b13ae278478a809b137d00ee023808f001d00e60d181510526272201bc01f006b14248cc8551006a06cc26240358a9a02ac2a880d280630024015c167000100a6089811b1049005e754860f0db2430435090b30fea047c0158551002e00c43f68034802f489c36c860f1d52430435090b3023e00ac0028c9f0052154402481ab255a052c24a91bb038a06ec3118085002d00d62a8804702ce00c41d880d50c460102018c04905721d6477d862304864172015c0490572011c0b3802b00921a142a6815f0ef20304311818f20b900ae2b2848b090602bc4124029a34e00962a7803e802f1a7406c4007811e0122000c017000e051461981b3193e00140d78861002e00940038145237600a4000802b05ee13dc183903d03820a6c0179239001d00be01180de8057011c00b8007186606cc64f8145000a06bc4304029800e30cc0d98029006a08ac43040299cce005c9138007028a46ec6d8819b023200ac668837d19a9001e0038db11afa0664733400783a2005c619822b0c62218400b8005020200a46d88017186608ac07181ad00f200bc01287db0c621124002810109ee156c72280011afa3a1401b81f701ae001c0328e71013a39e2014cdb1002e30cc11580e3035a01e401287db0c62024c12980011a6e03ec72281f701ae3a0488d8d36804b009400b8005193e30cc741800d02de14340ae80e3215e1ad435d834503a10096741801702a606b40718db1186604cc0e880310052003c09e8e5a802f30cc126801702fe11b401480490a2a0092014c149005100c60a4804900531a140918307077d0096007805c802f005c0d98826802f005c01280490d0a00a401d8fea8053141400b4025904e005c014850d001e0092014c02904a6157a012c1230582136c09e8025069100a62c48017904e00a400b8049045600e48498031078e0c0417b80150692173c2eb8285043a071c03981c90c2d00e6024813d001e050c2b04029802e012420780251e7e013c1a480370b8e3804024813d04a6003c0b88515097a0e5c03740178052157c014822b0ef2011c15d86850072041c81e86a5060e088400b834a807300a411585170a2600e4073856080731de40238e930952047433982bb00fa1c84125829b00b100a6413803b0d0a041c1838204804f438408481ab0d0a009c4ae8145037200ac64f80290db63a4c13d8169030e0ee42eb85e108be151401ac1331b6100a60a281ad01d2257486680470052152c0a6402981d2218200bc5d70bc2005c7e940258bae17840ca8223002f020c22e4013828e0642007c00f0022004c0078373218204d410e86db004a00540e0801704561e848238f0b055213dc91284330c6a06dc2cc80292026205c01a89c90cea04b201ac03502fa27747b289ba806b19d4174402993e205044df85ed0461005e8608013004a003c1b981c1026a00541ae80290a8a005c05e803513e20c6c66b907b1de20bdc01c4035a18200940078373038204d41ae8013002a005c05e8cbb202620547c6803502fa21644f14035863622d466b82f70f21005e4e689c902a21a2400b402999e636c405e818d139a22d44e440258026003c1b990c1026a1b6c0458025005203dc0a281d080531b6c09a90c1001e0dcc0098025011611b40298650804b08ac82380c90fb9005e80888151f1a182400a80a71f82216413685bb0b72278c808881d1d76205c3e68e9b063649ec1c383d3138a07e4808881908023c4c30480bd016210fc13880bf0b02169a009c013003204d410e86db0bee1844158847b04a200d48ea8c9f021e11f40a58145075e00a417e801701e600946af8d97032e335a01ac5f708f629dc0aa82a88053003c09a833f00d5009618d8014802704d4160800f06e6087436d83eb08f618442fb8a7708fa004c3168063055607d467f81550a2200ec0a280750272002c046401f9fc6000a008c33f0005003e00f801104ba0b0410e834b004a003c35392070a7a01a40568164801f009400782c1043a0d2c36d80290326) (ReplayFast.packedGroup 5 0x6400585510a9a004480e903d027a43fc006878c8023000c311875b0f1a1e2c006d0cd0e61002e0058033000d002e0008019000e000c2a7901d027a012407b82c100e2052c0208349027602d2003c007000200442a8800d0036052c8dd86350c62004c64f80050012000c00b888f0116223446d86a501ba0ae481e834905ba002c188401b800e000400880050032000c07980e91de200843ac4013800e00040088009004e04da008c0070051003e0688012801b000c02e400782ce004400390cb02ce003c00e8005193e006c006847b22ee0222006c55b02a60574006909705ae0af200dcc9f000a142409b85bd0036156a00ec5090006158423d916f016e31240d98012801f001c0b382c10a12000c007824d003a006c082813d00950076003812f001f059c1298007000a327c007808901221f6c94280cf061609e446d400f8582142409b802312b9001e0b390c101163d4400c8037000609ac00f800f027a1a140039043021a03fc92640078006002486581672182022c01b8019003e003c003826b1ea200740028c9f0a9e009446d888d0c6a1a942c68234804b327c0778f911fdd0076284803c801f0b040018ea70686025c44780ff039a0072003c5092052049403b81ca8007000c003800f02ce001c00780490002002400c80170052009c2a8889906f60094016885c8053000400c8173005100961bd81d7109618c43e84007805e00940178007000200ac19f895d069a03142ee402f805e1454126402f80860b041a6802f031200d4019402f8086006436d833f0051001e003834d0061008e353823a8037048c88c40158072006c0bb801502fa026c0a78081028203840438175091e3c1c383881b1ec2060c0ac4015803600540a8808102821a2401180df0072490440c8f13005e0adc0e0402f803605dc00a81510072036c040801b02821a241f79241103220547aa86070da2008c06f85670bd61f7c01d802f008e008c095403b803605d4268803a8073006c04083690281005600d808102820da400a81570002006c0bb80470102050429e801902ea00ec01f82230382182414f881901b6011c00d802301be159c2f58339007100fe00d808102821a2437b801b0046037c02386db0562053c2f88177002a055c01d80810282206406d856702da0ce201dc01b008e008c06f82130175005601d8015003602040a080470046037c09e921910e500ee00d8177005e006c0ba808102821a240238fdd01fa20542958f5508c60fb401cc26b029d00be13480468047011c00d800f004646840a040238046087400786db005e0fac15883f7088618442fb8a770032077407688970556)) (q (ReplayFast.packedGroup 2 0x4f40c5806d064a0142002c0012196002400280070d36059c1608ea71e66031c0628137062207942ba867f00cd002600381430002001c34d8003001202443c58165021a03fc03687648013001c34d800102ce1424004800b014a003c01b82a88017001c0008167036204c2004c0f10003001c00180010012) (ReplayFast.packedGroup 1 0x540018007000214240b38009000a0ca493490a3067e1a02002c00100060024003869b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26855 : (runProg 6 (evenMask 217) (s26855,get4 s26855 0) p26855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h47 h64 h78 h79 h91 h96 h106 h109 h112 h114 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26855 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1004 68),Z5114,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1929,(R (R (R Z6568 u30 30) u64 64) u128 128),Z1929,Z1929⟩,⟨(R u53 Z2817 53),(R (R Z7521 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4230 u114 114),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1165,Z5523,Z1165,Z1165⟩,⟨(R u120 Z2068 120),Z6852,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2976 121),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4602,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1379 91),Z5867,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2267 u48 48),(R Z7058 u30 30),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3263⟩,⟨⟨Z670,(R (R Z4778 u78 78) u114 114),Z670,Z670⟩,⟨(R u32 Z1614 32),(R Z6282 u47 47),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2623,Z7298,Z2623,Z2623⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3911,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),(R Z5178 u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1966,Z6682,Z1966,Z1966⟩,⟨(R u120 Z2892 120),(R Z7657 u47 47),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z248,Z4293,Z248,Z248⟩,⟨(R u32 Z1196 32),(R Z5672 u109 109),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u106 Z2166 106),(R (R Z6900 u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z487 u78 78),(R Z4644 u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1418 u27 27),Z6030,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2316 u47 47),(R Z7133 u30 30),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3378⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4815 u78 78),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R Z1738 u42 42),Z6334,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2675,Z7366,Z2675,Z2675⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4026 u78 78) u114 114),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1108,(R Z5260 u109 109),Z1108,Z1108⟩,⟨Z2004,(R (R Z6730 u64 64) u128 128),Z2004,Z2004⟩,⟨(R u57 Z2920 57),(R (R Z7722 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z328 u79 79),Z4414,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5720,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2186 106),Z6940,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u4 Z566 4),Z4701,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1479,Z6118,Z1479,Z1479⟩,⟨(R u112 Z2435 112),Z7184,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3462⟩,⟨⟨Z885,(R Z4850 u78 78),Z885,Z885⟩,⟨(R u4 Z1822 4),Z6418,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),(R Z7441 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4158 u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1135,Z5368,Z1135,Z1135⟩,⟨Z2027,(R Z6783 u30 30),Z2027,Z2027⟩,⟨(R u121 Z2939 121),(R Z7779 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4510,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1331,(R Z5795 u109 109),Z1331,Z1331⟩,⟨Z2230,(R (R Z7008 u64 64) u128 128),Z2230,Z2230⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u15 Z615 15),(R Z4751 u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z6222 u47 47),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R (R u112 Z2504 112) u128 128),(R Z7248 u30 30),(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,Z3543⟩,⟨⟨(R u91 Z958 91),(R (R Z4882 u78 78) u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1860 68),(R (R Z6492 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),(R Z7465 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),Z5139,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1939,Z6622,Z1939,Z1939⟩,⟨(R u53 Z2821 53),(R (R Z7545 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4245,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1174,Z5556,Z1174,Z1174⟩,⟨(R u120 (R u112 Z2073 112) 120),(R (R Z6868 u64 64) u128 128),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z428 65),Z4616,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1387 91),Z5962,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2271 106),(R Z7072 u30 30),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3339⟩,⟨⟨(R Z678 u30 30),(R Z4783 u78 78),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z6292 u64 64) u128 128),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2639,(R Z7304 u47 47),Z2639,Z2639⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3988 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),Z5190,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,Z6694,Z1971,Z1971⟩,⟨(R u120 Z2901 120),(R (R Z7672 u64 64) u128 128),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z253,Z4304,Z253,Z253⟩,⟨(R u120 Z1218 120),Z5679,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u106 Z2173 106),Z6910,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3052⟩,⟨⟨(R u91 Z535 91),(R Z4673 u114 114),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1430 91),Z6043,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2321 u47 47),Z7141,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3412⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4821 u78 78),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1765,(R (R Z6348 u64 64) u128 128),Z1765,Z1765⟩,⟨(R Z2692 u56 56),(R (R Z7387 u64 64) u128 128),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4037 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1116,Z5284,Z1116,Z1116⟩,⟨Z2010,(R Z6745 u47 47),Z2010,Z2010⟩,⟨(R u57 Z2927 57),(R Z7733 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z333 u79 79),Z4477,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1280 121),(R (R Z5726 u109 109) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,(R Z6949 u30 30),Z2198,Z2198⟩,(R Z3103 u128 128)⟩,⟨⟨(R u68 Z581 68),Z4706,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1498,Z6142,Z1498,Z1498⟩,⟨(R u112 Z2482 112),(R Z7192 u30 30),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3489⟩,⟨⟨Z911,(R Z4856 u78 78),Z911,Z911⟩,⟨(R u4 Z1831 4),Z6442,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2738 117),(R Z7447 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4170,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1150,Z5389,Z1150,Z1150⟩,⟨(R (R Z2051 u48 48) u56 56),(R (R Z6792 u64 64) u128 128),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u121 Z2943 121),(R (R Z7796 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4530 u114 114),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1338,(R (R Z5826 u109 109) u114 114),Z1338,Z1338⟩,⟨Z2235,(R (R Z7026 u64 64) u128 128),Z2235,Z2235⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4757 u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z6232 u64 64) u128 128),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7262 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3568⟩,⟨⟨(R u4 Z973 4),(R Z4895 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z6514,Z1871,Z1871⟩,⟨(R u53 Z2759 53),(R Z7476 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5157 u109 109),Z1023,Z1023⟩,⟨Z1949,(R (R Z6650 u64 64) u128 128),Z1949,Z1949⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z212 65),Z4252,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1178,Z5579,Z1178,Z1178⟩,⟨(R u57 Z2102 57),(R Z6878 u47 47),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3011 57)⟩,⟨⟨Z440,(R (R Z4628 u109 109) u114 114),Z440,Z440⟩,⟨(R u91 Z1391 91),Z5986,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2278,(R (R Z7081 u64 64) u128 128),Z2278,Z2278⟩,Z3353⟩,⟨⟨(R u15 Z710 15),(R Z4790 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u1 Z1663 1),Z6306,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,(R (R Z7331 u64 64) u128 128),Z2659,Z2659⟩,Z3679⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4002 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,Z5205,Z1088,Z1088⟩,⟨Z1975,(R (R (R Z6706 u47 47) u64 64) u128 128),Z1975,Z1975⟩,⟨(R u120 Z2908 120),(R (R Z7684 u64 64) u128 128),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z277,Z4310,Z277,Z277⟩,⟨Z1235,(R Z5693 u114 114),Z1235,Z1235⟩,⟨(R u106 Z2177 106),Z6917,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z551 4),(R Z4683 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,Z6074,Z1447,Z1447⟩,⟨Z2358,(R Z7160 u47 47),Z2358,Z2358⟩,Z3418⟩,⟨⟨(R u1 Z814 1),(R Z4838 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1796,(R Z6364 u30 30),Z1796,Z1796⟩,⟨(R u120 Z2709 120),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4046 u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1123,(R Z5302 u114 114),Z1123,Z1123⟩,⟨Z2014,(R Z6761 u47 47),Z2014,Z2014⟩,⟨(R u121 Z2931 121),(R (R (R Z7747 u30 30) u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4489 u114 114),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1310 u30 30),(R Z5731 u109 109),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2216,(R Z6979 u47 47),Z2216,Z2216⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z589 68),Z4722,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1535,Z6162,Z1535,Z1535⟩,⟨(R u112 Z2489 112),(R Z7199 u47 47),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3501⟩,⟨⟨Z917,(R Z4871 u78 78),Z917,Z917⟩,⟨(R u4 Z1837 4),Z6462,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2742 117),(R (R (R Z7452 u30 30) u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4188,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1155,(R Z5396 u109 109),Z1155,Z1155⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z6805 u64 64) u128 128),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z2947 57),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4548,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1369 91),(R Z5835 u109 109),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2239,(R (R Z7033 u64 64) u128 128),Z2239,Z2239⟩,Z3211⟩,⟨⟨Z654,(R Z4766 u78 78),Z654,Z654⟩,⟨(R u15 Z1573 15),Z6250,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2576,(R Z7280 u47 47),Z2576,Z2576⟩,Z3591⟩,⟨⟨(R u4 Z982 4),(R Z4902 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),(R Z6534 u30 30),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2763 53),(R (R Z7485 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1053 117),(R (R Z5166 u109 109) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1961,Z6666,Z1961,Z1961⟩,⟨(R u117 Z2845 117),(R (R Z7632 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4278,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,(R Z5655 u109 109),Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z6886,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3028 121)⟩,⟨⟨(R Z464 u42 42),(R Z4638 u109 109),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u32 Z1405 32),Z6014,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u106 Z2282 106),(R (R Z7117 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3372⟩,⟨⟨(R u15 Z717 15),(R Z4796 u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1698 65),Z6318,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,(R Z7353 u30 30),Z2666,Z2666⟩,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4013 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1101 u30 30),Z5234,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1990,Z6713,Z1990,Z1990⟩,⟨(R u57 Z2914 57),(R (R (R Z7696 u30 30) u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4398 u114 114),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5706,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2182 106),(R Z6929 u47 47),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3088⟩,⟨⟨(R u4 Z560 4),(R Z4690 u114 114),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1472 u30 30),(R (R Z6100 u64 64) u128 128),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 (R u106 Z2386 106) 112),(R (R Z7172 u64 64) u128 128),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3455⟩,⟨⟨Z871,(R Z4844 u78 78),Z871,Z871⟩,⟨Z1815,Z6394,Z1815,Z1815⟩,⟨(R u53 Z2724 53),Z7402,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4134,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1127,Z5312,Z1127,Z1127⟩,⟨Z2022,Z6770,Z2022,Z2022⟩,⟨(R u121 Z2935 121),(R (R (R Z7765 u30 30) u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4494,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1320,Z5750,Z1320,Z1320⟩,⟨Z2222,(R (R Z6998 u30 30) u47 47),Z2222,Z2222⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z602 15),Z4729,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6174,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 Z2498 112),(R Z7235 u47 47),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3531⟩,⟨⟨(R Z942 u27 27),(R (R (R Z4877 u78 78) u109 109) u114 114),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1853 68),(R Z6482 u47 47),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),Z7459,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4210,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1161,Z5411,Z1161,Z1161⟩,⟨(R u120 Z2062 120),(R Z6844 u30 30),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2953 57),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4592 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1374 91),(R Z5856 u114 114),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2250,Z7042,Z2250,Z2250⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z661,(R Z4772 u78 78),Z661,Z661⟩,⟨(R u91 Z1597 91),Z6266,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2582,(R (R Z7289 u64 64) u128 128),Z2582,Z2582⟩,Z3596⟩,⟨⟨(R u4 Z989 4),Z5085,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),(R Z6550 u30 30),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2787 117),(R Z7502 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1006 68),(R Z5130 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1931,Z6594,Z1931,Z1931⟩,⟨(R u53 Z2818 53),(R (R Z7528 u30 30) u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4234,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1167,(R Z5526 u114 114),Z1167,Z1167⟩,⟨(R u120 (R u112 Z2070 112) 120),Z6854,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4610,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1381 91),Z5868,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2268 u42 42) u48 48),Z7059,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3317⟩,⟨⟨(R Z675 u30 30),(R Z4779 u78 78),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u32 Z1623 32),(R Z6284 u47 47),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2634,Z7299,Z2634,Z2634⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3967,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),(R Z5181 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1968,(R (R Z6686 u64 64) u128 128),Z1968,Z1968⟩,⟨(R u120 Z2895 120),(R (R Z7659 u64 64) u128 128),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z249,Z4294,Z249,Z249⟩,⟨(R Z1205 u56 56),(R Z5674 u114 114),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 Z2167 106),Z6901,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u121 Z3039 121)⟩,⟨⟨Z493,(R Z4645 u109 109),Z493,Z493⟩,⟨(R u91 Z1422 91),Z6034,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2318 u47 47),(R (R Z7134 u30 30) u47 47),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3380⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4817 u78 78),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u106 Z1743 106),(R Z6338 u47 47),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2680,(R Z7367 u47 47),Z2680,Z2680⟩,Z3694⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4029 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1113,Z5266,Z1113,Z1113⟩,⟨Z2005,(R Z6738 u30 30),Z2005,Z2005⟩,⟨(R u57 Z2921 57),(R (R Z7729 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z329 u79 79),Z4416,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5722,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2187 106),Z6942,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u68 Z574 68),Z4702,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1495,Z6126,Z1495,Z1495⟩,⟨Z2444,(R Z7185 u47 47),Z2444,Z2444⟩,Z3465⟩,⟨⟨Z887,(R (R Z4851 u78 78) u109 109),Z887,Z887⟩,⟨(R u4 Z1825 4),Z6422,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2735 53),(R (R Z7443 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3743⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4166 u114 114),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1137,Z5370,Z1137,Z1137⟩,⟨Z2028,Z6784,Z2028,Z2028⟩,⟨(R u121 Z2940 121),(R Z7784 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4518,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1335,Z5810,Z1335,Z1335⟩,⟨Z2232,(R (R Z7015 u64 64) u128 128),Z2232,Z2232⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4752 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 Z1557 32),(R Z6224 u47 47),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R u112 Z2505 112) u128 128),(R (R Z7254 u30 30) u47 47),(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,Z3550⟩,⟨⟨(R u91 Z961 91),(R (R Z4891 u78 78) u114 114),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1862 68),(R Z6494 u30 30),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2752 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3877,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),(R Z5142 u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1942,(R (R Z6626 u64 64) u128 128),Z1942,Z1942⟩,⟨(R u53 Z2822 53),(R (R Z7566 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4246,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1175,(R Z5561 u109 109),Z1175,Z1175⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6872,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z430 65),Z4618,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1388 91),Z5966,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u106 Z2272 106),Z7073,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3341⟩,⟨⟨(R u15 Z706 15),(R Z4785 u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6294,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2646,(R (R Z7306 u64 64) u128 128),Z2646,Z2646⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3993 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,Z5191,Z1070,Z1070⟩,⟨Z1972,(R (R Z6698 u64 64) u128 128),Z1972,Z1972⟩,⟨(R u120 Z2904 120),(R Z7675 u47 47),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z264,Z4305,Z264,Z264⟩,⟨(R u120 Z1221 120),(R Z5684 u109 109),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u106 Z2174 106),Z6913,(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3072⟩,⟨⟨(R Z541 u79 79),(R Z4674 u114 114),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1435,Z6046,Z1435,Z1435⟩,⟨Z2348,Z7143,Z2348,Z2348⟩,Z3413⟩,⟨⟨(R u32 Z770 32),(R Z4823 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1770,Z6350,Z1770,Z1770⟩,⟨(R u120 Z2697 120),(R (R Z7391 u64 64) u128 128),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4038 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1117,(R Z5289 u109 109),Z1117,Z1117⟩,⟨Z2011,(R (R Z6747 u64 64) u128 128),Z2011,Z2011⟩,⟨(R u57 Z2928 57),(R (R Z7738 u30 30) u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z334,Z4478,Z334,Z334⟩,⟨Z1288,(R Z5727 u109 109),Z1288,Z1288⟩,⟨(R Z2210 u47 47),(R (R Z6958 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u68 Z583 68),Z4707,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1499,Z6146,Z1499,Z1499⟩,⟨(R u112 Z2484 112),Z7193,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3493⟩,⟨⟨(R Z913 u114 114),(R Z4857 u78 78),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u4 Z1833 4),(R (R Z6446 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2739 117),(R Z7448 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4181,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1151,(R Z5392 u109 109),Z1151,Z1151⟩,⟨(R Z2052 u48 48),(R Z6796 u30 30),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2944 121),Z7797,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4534,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1339,(R (R Z5827 u109 109) u114 114),Z1339,Z1339⟩,⟨Z2236,(R Z7028 u47 47),Z2236,Z2236⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4760 u78 78) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u15 Z1567 15),Z6234,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7264 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3586⟩,⟨⟨(R u4 Z976 4),(R Z4896 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),Z6526,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),(R (R Z7478 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),(R Z5159 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1954,(R (R Z6652 u64 64) u128 128),Z1954,Z1954⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z7604 u64 64) u128 128),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z213 65),Z4258,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1179,Z5584,Z1179,Z1179⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6880 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z3013 57)⟩,⟨⟨Z452,(R Z4629 u109 109),Z452,Z452⟩,⟨(R u91 Z1392 91),(R Z5990 u30 30),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z7086,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,Z3355⟩,⟨⟨(R u15 Z711 15),(R (R Z4791 u78 78) u109 109),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u65 Z1689 65),(R Z6310 u30 30),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,(R Z7340 u47 47),Z2660,Z2660⟩,Z3680⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4004 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1095,Z5206,Z1095,Z1095⟩,⟨Z1976,(R (R (R Z6708 u47 47) u64 64) u128 128),Z1976,Z1976⟩,⟨(R (R u120 Z2909 120) u128 128),(R (R (R Z7686 u47 47) u64 64) u128 128),(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨(R Z279 u78 78),Z4312,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1242 57),(R Z5695 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2178 106),Z6923,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u4 Z554 4),(R Z4685 u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1469 u30 30),Z6078,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2368,(R Z7167 u47 47),Z2368,Z2368⟩,Z3420⟩,⟨⟨(R u65 Z840 65),(R Z4840 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1808,Z6370,Z1808,Z1808⟩,⟨(R u120 Z2710 120),(R (R Z7397 u64 64) u128 128),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4048 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1124,Z5306,Z1124,Z1124⟩,⟨Z2016,(R (R Z6763 u64 64) u128 128),Z2016,Z2016⟩,⟨(R u121 Z2932 121),(R (R (R Z7753 u30 30) u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4490 u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1311 u30 30),(R Z5740 u114 114),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2219,(R (R Z6981 u64 64) u128 128),Z2219,Z2219⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z590 68),Z4726,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z6166 u64 64) u128 128),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 Z2491 112),(R (R Z7201 u64 64) u128 128),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3505⟩,⟨⟨Z924,(R Z4873 u78 78),Z924,Z924⟩,⟨(R u4 Z1838 4),Z6466,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),Z7453,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4190,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1156,(R Z5405 u114 114),Z1156,Z1156⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R Z6828 u64 64) u128 128),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z2948 57),(R (R Z7817 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4550,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1370 91),(R Z5836 u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2240,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2240,Z2240⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z656,(R Z4767 u78 78),Z656,Z656⟩,⟨(R u91 Z1590 91),(R Z6254 u30 30),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2579,(R (R Z7282 u64 64) u128 128),Z2579,Z2579⟩,Z3593⟩,⟨⟨(R u4 Z984 4),(R Z4903 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),(R Z6538 u30 30),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1056 117),(R Z5169 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1962,(R (R Z6672 u64 64) u128 128),Z1962,Z1962⟩,⟨(R u117 Z2846 117),(R Z7640 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z225,(R Z4282 u109 109),Z225,Z225⟩,⟨(R u32 Z1184 32),Z5660,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2125 121),(R Z6891 u30 30),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z466 u42 42),(R Z4641 u109 109),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u32 Z1407 32),(R Z6018 u47 47),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u106 Z2284 106),(R (R Z7127 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3373⟩,⟨⟨(R u15 Z719 15),(R Z4797 u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u65 Z1700 65),Z6322,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,(R Z7358 u30 30),Z2668,Z2668⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4016 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1103,Z5249,Z1103,Z1103⟩,⟨(R Z1998 u47 47),Z6716,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2916 57),(R Z7702 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z297,Z4402,Z297,Z297⟩,⟨(R u121 Z1268 121),Z5707,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2183 106),(R (R Z6931 u64 64) u128 128),(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3092⟩,⟨⟨(R u4 Z561 4),(R Z4691 u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1473,Z6106,Z1473,Z1473⟩,⟨(R u106 Z2391 106),Z7173,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3456⟩,⟨⟨Z877,(R Z4846 u78 78),Z877,Z877⟩,⟨Z1816,(R (R Z6398 u64 64) u128 128),Z1816,Z1816⟩,⟨(R u53 Z2725 53),(R (R Z7410 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4142,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1128,Z5337,Z1128,Z1128⟩,⟨Z2023,Z6775,Z2023,Z2023⟩,⟨(R u121 Z2936 121),(R (R (R (R Z7767 u30 30) u47 47) u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4502,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1325,Z5751,Z1325,Z1325⟩,⟨Z2224,(R (R (R Z7000 u30 30) u64 64) u128 128),Z2224,Z2224⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z603 15),Z4730,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6194 u30 30),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R u112 Z2501 112) u128 128),(R (R Z7237 u64 64) u128 128),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,Z3534⟩,⟨⟨(R u91 Z948 91),(R (R Z4878 u78 78) u109 109),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1854 68),Z6486,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2748 117),(R (R Z7460 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4218,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1162,Z5415,Z1162,Z1162⟩,⟨(R u120 (R u112 Z2064 112) 120),(R (R Z6845 u30 30) u47 47),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u57 Z2955 57),(R (R Z7832 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4597 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1375 91),(R Z5861 u114 114),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2252,Z7048,Z2252,Z2252⟩,(R Z3237 u47 47)⟩,⟨⟨Z663,(R Z4773 u78 78),Z663,Z663⟩,⟨(R (R Z1603 u79 79) u96 96),Z6270,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2584,(R Z7290 u47 47),Z2584,Z2584⟩,Z3613⟩,⟨⟨(R u4 Z990 4),Z5087,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1919 u109 109),(R (R Z6558 u30 30) u47 47),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2788 117),Z7503,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1008 68),Z5135,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1935,(R (R Z6598 u64 64) u128 128),Z1935,Z1935⟩,⟨(R u53 Z2819 53),(R (R (R Z7530 u30 30) u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4242,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1169,Z5527,Z1169,Z1169⟩,⟨(R u112 Z2071 112),(R (R Z6855 u64 64) u128 128),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R (R Z7850 u47 47) u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4613,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1384 91),Z5872,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z7064,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,Z3331⟩,⟨⟨(R Z676 u30 30),(R Z4781 u78 78),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u32 (R Z1627 u30 30) 32),Z6286,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2635,Z7301,Z2635,Z2635⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3982 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),(R Z5182 u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1969,(R (R Z6688 u64 64) u128 128),Z1969,Z1969⟩,⟨(R u120 Z2897 120),(R (R Z7666 u64 64) u128 128),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z250,Z4302,Z250,Z250⟩,⟨(R u120 Z1212 120),Z5677,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u106 Z2169 106),Z6902,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z517 u27 27),(R Z4646 u109 109),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1424 91),Z6038,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2319 u47 47),(R (R (R Z7136 u30 30) u64 64) u128 128),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3382⟩,⟨⟨Z758,(R (R Z4818 u78 78) u109 109),Z758,Z758⟩,⟨(R u106 Z1749 106),Z6342,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2681,(R (R Z7369 u64 64) u128 128),Z2681,Z2681⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4030 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,Z5267,Z1114,Z1114⟩,⟨Z2007,Z6739,Z2007,Z2007⟩,⟨(R u57 Z2922 57),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z330,Z4418,Z330,Z330⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5723,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2188 106),(R Z6943 u47 47),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u68 Z577 68),Z4704,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1496,(R Z6130 u30 30),Z1496,Z1496⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z7187 u64 64) u128 128),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3467⟩,⟨⟨Z888,(R (R Z4853 u78 78) u114 114),Z888,Z888⟩,⟨(R u4 Z1827 4),Z6426,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2736 53),(R Z7444 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4167 u114 114),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1141,Z5372,Z1141,Z1141⟩,⟨Z2029,Z6787,Z2029,Z2029⟩,⟨(R u121 Z2941 121),(R (R Z7793 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4520,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1336,Z5814,Z1336,Z1336⟩,⟨Z2233,(R Z7019 u47 47),Z2233,Z2233⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4754 u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z6226,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R (R u112 Z2506 112) u128 128),(R (R (R Z7256 u30 30) u64 64) u128 128),(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3563⟩,⟨⟨Z966,(R (R Z4892 u78 78) u114 114),Z966,Z966⟩,⟨(R u68 Z1863 68),Z6502,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2753,(R (R Z7473 u64 64) u128 128),Z2753,Z2753⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1015 68),Z5146,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1945,(R (R Z6628 u64 64) u128 128),Z1945,Z1945⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7577 u64 64) u128 128),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z207 65),Z4248,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1176,(R Z5564 u109 109),Z1176,Z1176⟩,⟨Z2083,(R (R Z6873 u64 64) u128 128),Z2083,Z2083⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4625 u109 109) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1389 91),Z5970,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u112 Z2274 112),Z7077,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3351⟩,⟨⟨(R u15 Z707 15),(R Z4787 u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z6298,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2649,(R Z7310 u30 30),Z2649,Z2649⟩,Z3671⟩⟩,⟨⟨⟨Z35,(R Z3994 u78 78),Z35,Z35⟩,⟨Z1076,Z5192,Z1076,Z1076⟩,⟨Z1973,(R (R Z6700 u64 64) u128 128),Z1973,Z1973⟩,⟨(R (R u120 Z2906 120) u128 128),(R (R Z7677 u64 64) u128 128),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R Z275 u78 78),Z4306,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u120 Z1224 120),(R Z5685 u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u106 Z2175 106),(R Z6914 u47 47),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R Z3073 u64 64)⟩,⟨⟨Z546,(R Z4681 u114 114),Z546,Z546⟩,⟨Z1436,Z6058,Z1436,Z1436⟩,⟨Z2356,(R (R Z7144 u64 64) u128 128),Z2356,Z2356⟩,Z3415⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4824 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1782,Z6354,Z1782,Z1782⟩,⟨(R u120 Z2698 120),(R Z7392 u47 47),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4042 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1118,(R Z5290 u109 109),Z1118,Z1118⟩,⟨Z2012,Z6749,Z2012,Z2012⟩,⟨(R u57 Z2929 57),(R Z7739 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4480,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1296,(R Z5729 u109 109),Z1296,Z1296⟩,⟨(R Z2212 u47 47),(R Z6968 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3105⟩,⟨⟨(R u68 Z586 68),Z4708,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1531,Z6154,Z1531,Z1531⟩,⟨(R u112 Z2485 112),Z7197,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3495⟩,⟨⟨(R Z914 u114 114),(R Z4858 u78 78),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u4 Z1834 4),(R (R Z6448 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),(R Z7449 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4182,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1153,(R Z5394 u109 109),Z1153,Z1153⟩,⟨(R Z2053 u56 56),Z6797,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2945 121),(R (R Z7807 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4545,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1340,(R Z5829 u109 109),Z1340,Z1340⟩,⟨Z2237,(R (R Z7030 u64 64) u128 128),Z2237,Z2237⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4762 u78 78) u114 114),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1568,Z6238,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7269 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3587⟩,⟨⟨(R u4 Z978 4),(R Z4897 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),(R (R Z6530 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2761 53),(R (R Z7482 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),Z5160,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1957,Z6654,Z1957,Z1957⟩,⟨(R u117 Z2843 117),(R Z7615 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4266,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1180,Z5586,Z1180,Z1180⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z3026 121)⟩,⟨⟨Z461,(R Z4630 u109 109),Z461,Z461⟩,⟨(R u91 Z1393 91),Z5994,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R (R Z7094 u64 64) u128 128),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,Z3357⟩,⟨⟨(R u15 Z713 15),(R (R Z4793 u78 78) u114 114),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1692 65),Z6314,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,(R (R Z7342 u64 64) u128 128),Z2661,Z2661⟩,Z3683⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4005 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1098 u30 30),Z5207,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1977,(R (R Z6710 u64 64) u128 128),Z1977,Z1977⟩,⟨(R (R u120 Z2910 120) u128 128),(R (R Z7687 u64 64) u128 128),(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R Z280 u78 78),Z4374,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u57 Z1253 57),(R Z5697 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2179 106),Z6925,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3086⟩,⟨⟨(R u4 Z555 4),(R Z4686 u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1470 u30 30),Z6094,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2370 u42 42) u48 48),(R (R Z7169 u64 64) u128 128),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,Z3422⟩,⟨⟨(R u65 Z843 65),(R (R Z4841 u78 78) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1813,Z6378,Z1813,Z1813⟩,⟨(R Z2716 u114 114),Z7399,(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4122,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1125,Z5310,Z1125,Z1125⟩,⟨Z2018,Z6764,Z2018,Z2018⟩,⟨(R u121 Z2933 121),(R (R (R Z7758 u30 30) u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4491 u114 114),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1314 u30 30),(R Z5742 u114 114),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2220,(R Z6989 u47 47),Z2220,Z2220⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z592 68),Z4727,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1548 u96 96),(R (R Z6168 u64 64) u128 128),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 Z2493 112),(R Z7212 u47 47),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3527⟩,⟨⟨(R Z938 u27 27),(R Z4874 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1848 68),Z6470,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),Z7457,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4198,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1158,(R Z5407 u114 114),Z1158,Z1158⟩,⟨(R u112 Z2058 112),(R (R Z6838 u64 64) u128 128),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2950 57),(R Z7820 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z384,Z4551,Z384,Z384⟩,⟨(R u91 Z1372 91),(R Z5837 u109 109),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2241,(R (R Z7036 u64 64) u128 128),Z2241,Z2241⟩,(R Z3233 u64 64)⟩,⟨⟨Z657,(R Z4768 u78 78),Z657,Z657⟩,⟨(R u91 Z1592 91),(R Z6256 u30 30),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2580,(R (R Z7286 u64 64) u128 128),Z2580,Z2580⟩,Z3594⟩,⟨⟨(R u4 Z986 4),(R Z5067 u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),(R Z6542 u30 30),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R (R Z7488 u64 64) u128 128),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),(R Z5170 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1963,Z6674,Z1963,Z1963⟩,⟨(R u117 Z2847 117),(R (R Z7642 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z228,(R Z4290 u114 114),Z228,Z228⟩,⟨(R u32 Z1187 32),Z5661,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u106 Z2163 106),Z6897,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u106 Z476 106),(R Z4642 u109 109),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u32 Z1412 32),Z6022,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 Z2285 112),(R Z7128 u30 30),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3375⟩,⟨⟨(R u15 Z722 15),(R Z4798 u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1712,Z6326,Z1712,Z1712⟩,⟨Z2669,(R (R Z7359 u30 30) u47 47),Z2669,Z2669⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4018 u78 78) u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1104,Z5257,Z1104,Z1104⟩,⟨(R Z2001 u47 47),Z6725,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2917 57),(R (R Z7704 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z301 15),Z4404,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1270 121),(R Z5717 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2184 106),Z6932,(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3093⟩,⟨⟨(R u4 Z563 4),(R Z4692 u114 114),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1475,Z6110,Z1475,Z1475⟩,⟨(R u112 Z2432 112),(R Z7178 u30 30),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3458⟩,⟨⟨Z879,(R Z4847 u78 78),Z879,Z879⟩,⟨Z1817,(R (R Z6400 u64 64) u128 128),Z1817,Z1817⟩,⟨(R u53 Z2728 53),(R Z7431 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4143,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1129,Z5360,Z1129,Z1129⟩,⟨Z2024,(R (R Z6778 u64 64) u128 128),Z2024,Z2024⟩,⟨(R u121 Z2937 121),(R (R (R Z7768 u30 30) u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4506,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1326,Z5752,Z1326,Z1326⟩,⟨Z2226,Z7005,Z2226,Z2226⟩,Z3158⟩,⟨⟨Z609,Z4731,Z609,Z609⟩,⟨Z1553,Z6206,Z1553,Z1553⟩,⟨(R u112 Z2502 112),(R Z7245 u47 47),(R u112 Z2502 112),(R u112 Z2502 112)⟩,Z3536⟩,⟨⟨(R u91 Z952 91),(R (R Z4880 u78 78) u109 109),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1857 68),(R (R Z6489 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2749 117),Z7462,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4220,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1163,Z5416,Z1163,Z1163⟩,⟨(R u120 Z2066 120),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2973 121),(R Z7834 u47 47),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4598 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1377 91),(R Z5862 u114 114),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R Z7052 u64 64) u128 128),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R Z3258 u128 128)⟩,⟨⟨Z665,(R Z4775 u78 78),Z665,Z665⟩,⟨(R u32 Z1611 32),Z6274,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2585,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2585,Z2585⟩,Z3614⟩,⟨⟨(R u68 Z999 68),(R Z5107 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,(R Z6562 u30 30),Z1924,Z1924⟩,⟨(R u117 Z2789 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1010 68),Z5137,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,(R (R Z6600 u64 64) u128 128),Z1937,Z1937⟩,⟨(R u53 Z2820 53),(R (R Z7538 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z188 1),Z4243,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1172,(R Z5534 u109 109),Z1172,Z1172⟩,⟨(R u120 Z2072 120),(R (R Z6862 u64 64) u128 128),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2999,(R (R (R Z7852 u47 47) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z427 65),Z4614,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1386 91),Z5958,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u106 Z2270 106),(R (R Z7067 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3337⟩,⟨⟨(R Z677 u30 30),(R Z4782 u78 78),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z6290 u64 64) u128 128),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2637,Z7302,Z2637,Z2637⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3986 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),Z5186,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1970,(R Z6690 u47 47),Z1970,Z1970⟩,⟨(R u120 Z2898 120),(R Z7670 u47 47),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z251,Z4303,Z251,Z251⟩,⟨(R u120 Z1215 120),Z5678,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u106 Z2171 106),Z6908,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z529 91),(R Z4647 u109 109),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1429 91),Z6042,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2320,Z7137,Z2320,Z2320⟩,Z3384⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z4820 u78 78) u114 114),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1761 u114 114),(R (R Z6346 u64 64) u128 128),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2689 u56 56),(R (R Z7382 u64 64) u128 128),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4032 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1115,Z5282,Z1115,Z1115⟩,⟨Z2008,Z6744,Z2008,Z2008⟩,⟨(R u57 Z2926 57),(R (R Z7732 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z332 u79 79),Z4470,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1279 121),Z5724,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,(R (R Z6945 u64 64) u128 128),Z2189,Z2189⟩,Z3102⟩,⟨⟨(R u68 Z580 68),Z4705,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1497,Z6134,Z1497,Z1497⟩,⟨(R u112 Z2481 112),Z7191,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3488⟩,⟨⟨Z901,(R Z4854 u78 78),Z901,Z901⟩,⟨(R u4 Z1828 4),Z6430,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2737 117),(R Z7445 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4169,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1146,Z5387,Z1146,Z1146⟩,⟨Z2030,(R Z6790 u47 47),Z2030,Z2030⟩,⟨(R u121 Z2942 121),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4529 u114 114),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1337,Z5815,Z1337,Z1337⟩,⟨Z2234,(R (R Z7021 u64 64) u128 128),Z2234,Z2234⟩,(R Z3183 u30 30)⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4756 u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1562 32),(R (R Z6230 u64 64) u128 128),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7261,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3566⟩,⟨⟨Z970,(R (R Z4893 u78 78) u114 114),Z970,Z970⟩,⟨(R u68 Z1864 68),Z6510,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2758 53),Z7474,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),Z5147,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1948,(R Z6642 u47 47),Z1948,Z1948⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z7587 u64 64) u128 128),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z208 65),Z4250,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1177,(R Z5565 u109 109),Z1177,Z1177⟩,⟨(R u57 Z2095 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3010 57)⟩,⟨⟨Z436,(R (R Z4626 u109 109) u114 114),Z436,Z436⟩,⟨(R u91 Z1390 91),Z5982,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 Z2275 112),(R Z7079 u47 47),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3352⟩,⟨⟨(R u15 Z708 15),(R Z4788 u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1659,Z6302,Z1659,Z1659⟩,⟨Z2658,(R (R Z7319 u64 64) u128 128),Z2658,Z2658⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4001 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1082,(R Z5200 u109 109),Z1082,Z1082⟩,⟨Z1974,(R Z6702 u47 47),Z1974,Z1974⟩,⟨(R (R u120 Z2907 120) u128 128),(R (R Z7681 u64 64) u128 128),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R Z276 u78 78),Z4308,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1229 u96 96),(R Z5686 u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2176 106),(R (R Z6916 u64 64) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z548 4),(R Z4682 u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1446 u96 96),(R Z6062 u30 30),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2357,(R Z7155 u47 47),Z2357,Z2357⟩,Z3417⟩,⟨⟨Z811,(R Z4825 u78 78),Z811,Z811⟩,⟨Z1787,(R Z6362 u30 30),Z1787,Z1787⟩,⟨(R u120 Z2699 120),(R (R Z7394 u64 64) u128 128),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4045 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1119,(R Z5291 u109 109),Z1119,Z1119⟩,⟨Z2013,Z6755,Z2013,Z2013⟩,⟨(R u121 Z2930 121),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4482 u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1302,(R Z5730 u109 109),Z1302,Z1302⟩,⟨(R Z2215 u47 47),(R (R Z6970 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z587 68),Z4721,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1533,(R Z6158 u47 47),Z1533,Z1533⟩,⟨(R u112 Z2487 112),Z7198,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3498⟩,⟨⟨(R Z916 u114 114),(R (R Z4868 u78 78) u109 109),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u4 Z1836 4),(R Z6454 u30 30),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),(R (R Z7450 u30 30) u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4186,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1154,(R Z5395 u109 109),Z1154,Z1154⟩,⟨(R (R Z2054 u48 48) u56 56),Z6798,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z2946,(R (R Z7814 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z377 68),Z4546,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1368 91),(R Z5831 u109 109),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2238,(R Z7031 u47 47),Z2238,Z2238⟩,Z3209⟩,⟨⟨Z653,(R Z4765 u78 78),Z653,Z653⟩,⟨(R u15 Z1569 15),Z6242,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7275 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3589⟩,⟨⟨(R u4 Z980 4),(R Z4901 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),(R (R Z6532 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2762 53),(R Z7483 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1038 53),Z5164,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1959,(R Z6662 u47 47),Z1959,Z1959⟩,⟨(R u117 Z2844 117),(R Z7620 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4270,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1181,Z5654,Z1181,Z1181⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6883 u64 64) u128 128),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z3027 121)⟩,⟨⟨(R Z462 u42 42),(R Z4637 u109 109),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1394,Z6006,Z1394,Z1394⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z7108 u30 30),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,Z3359⟩,⟨⟨(R u15 Z716 15),(R Z4794 u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1694 65),Z6316,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,(R (R Z7352 u64 64) u128 128),Z2665,Z2665⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4008 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1100 u30 30),Z5233,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1984,(R (R Z6712 u64 64) u128 128),Z1984,Z1984⟩,⟨(R (R u120 Z2911 120) u128 128),(R (R Z7694 u30 30) u47 47),(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨Z281,Z4386,Z281,Z281⟩,⟨(R u57 Z1254 57),Z5705,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2180 106),Z6928,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3087⟩,⟨⟨(R u4 Z557 4),(R Z4689 u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1471 u30 30),(R (R Z6098 u64 64) u128 128),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 (R u106 Z2385 106) 112),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3451⟩,⟨⟨Z864,(R (R Z4843 u78 78) u114 114),Z864,Z864⟩,⟨Z1814,(R Z6390 u47 47),Z1814,Z1814⟩,⟨(R u53 Z2721 53),(R Z7401 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4126,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1126,Z5311,Z1126,Z1126⟩,⟨Z2021,(R Z6769 u30 30),Z2021,Z2021⟩,⟨(R u121 Z2934 121),(R (R (R Z7762 u30 30) u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4493,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1317,Z5746,Z1317,Z1317⟩,⟨Z2221,(R (R Z6991 u64 64) u128 128),Z2221,Z2221⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z599,Z4728,Z599,Z599⟩,⟨(R (R Z1549 u78 78) u96 96),Z6170,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 Z2495 112),(R Z7224 u47 47),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3530⟩,⟨⟨(R Z941 u27 27),(R Z4875 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1851 68),Z6474,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2745 117),(R Z7458 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4206,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1160,Z5409,Z1160,Z1160⟩,⟨(R u120 Z2059 120),(R Z6842 u30 30),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2951 57),(R Z7824 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z387,Z4552,Z387,Z387⟩,⟨(R u91 Z1373 91),(R Z5855 u114 114),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2242,Z7038,Z2242,Z2242⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z659,(R Z4770 u78 78),Z659,Z659⟩,⟨Z1594,Z6260,Z1594,Z1594⟩,⟨Z2581,(R Z7287 u47 47),Z2581,Z2581⟩,Z3595⟩,⟨⟨(R u4 Z987 4),Z5072,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1909 117),(R Z6546 u30 30),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7501,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3907,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),(R Z5171 u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1965,(R Z6678 u47 47),Z1965,Z1965⟩,⟨(R u117 Z2848 117),(R (R (R Z7651 u30 30) u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z243,(R Z4291 u114 114),Z243,Z243⟩,⟨(R u32 Z1193 32),Z5662,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u106 Z2164 106),(R Z6898 u47 47),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u106 Z482 106),(R Z4643 u109 109),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u32 Z1413 32),(R (R Z6028 u64 64) u128 128),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 Z2287 112),(R Z7132 u30 30),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3376⟩,⟨⟨(R u15 Z726 15),(R Z4814 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1734 u42 42),Z6330,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2674,(R (R (R Z7361 u30 30) u64 64) u128 128),Z2674,Z2674⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4025 u78 78) u114 114),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1105,Z5259,Z1105,Z1105⟩,⟨(R Z2003 u47 47),Z6727,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2918 57),(R (R Z7711 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z304,Z4410,Z304,Z304⟩,⟨(R u121 Z1271 121),(R Z5719 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2185 106),Z6937,(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3098⟩,⟨⟨(R u4 Z564 4),Z4698,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1476,Z6114,Z1476,Z1476⟩,⟨(R u112 Z2433 112),Z7179,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3460⟩,⟨⟨Z882,(R Z4848 u78 78),Z882,Z882⟩,⟨Z1818,Z6402,Z1818,Z1818⟩,⟨(R u53 Z2729 53),(R (R Z7433 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4154,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1134,Z5364,Z1134,Z1134⟩,⟨Z2026,Z6781,Z2026,Z2026⟩,⟨(R u121 Z2938 121),(R (R Z7775 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4509,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1328,(R Z5793 u109 109),Z1328,Z1328⟩,⟨Z2228,(R Z7006 u47 47),Z2228,Z2228⟩,(R Z3179 u64 64)⟩,⟨⟨(R u15 Z612 15),Z4732,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u32 Z1555 32),Z6218,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R u112 Z2503 112) u128 128),(R (R Z7247 u64 64) u128 128),(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,Z3540⟩,⟨⟨(R u91 Z954 91),(R (R Z4881 u78 78) u109 109),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1859 68),(R (R Z6490 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2750 117),Z7463,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3799⟩⟩,⟨⟨⟨Z175,(R Z4222 u109 109),Z175,Z175⟩,⟨Z1164,Z5417,Z1164,Z1164⟩,⟨(R u112 Z2067 112),Z6848,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7839 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4601,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1378 91),Z5866,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2266 u42 42),Z7053,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3259 u128 128)⟩,⟨⟨Z667,(R (R Z4776 u78 78) u109 109),Z667,Z667⟩,⟨(R u32 Z1612 32),Z6278,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2613,(R Z7297 u30 30),Z2613,Z2613⟩,Z3615⟩,⟨⟨(R u68 Z1002 68),(R Z5109 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1925,(R (R (R Z6566 u30 30) u64 64) u128 128),Z1925,Z1925⟩,⟨Z2806,(R Z7512 u30 30),Z2806,Z2806⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26855 ok26855)
