import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s34953 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178821) (lf 140752253059152) (lf 90117)) (node (lf 11879653543) (lf 1080981565829988380) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 1153009474932572172) (lf 5436416069) (lf 5436416069)) (node (lf 2056431) (lf 6789122479731647971354) (lf 2056431) (lf 2056431))) (node (node (lf 1384593) (lf 3375481) (lf 1384593) (lf 1384593)) (node (lf 97318524510351) (lf 139651667968076) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071978770998018190) (lf 5903633721598635327502) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1085498367919587504) (lf 1153018272367902752) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879456909) (lf 15436144742) (lf 11879456909) (lf 11879456909)) (node (lf 103915996881045) (lf 8855365009061525962828) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 7010456383720266088468) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 1153042462026727462) (lf 1007707) (lf 1007707))) (node (node (lf 12483518602) (lf 117656670388310) (lf 12483518602) (lf 12483518602)) (node (lf 138551150198956) (lf 138003473989712) (lf 138551150198956) (lf 138551150198956)) (node (lf 843875) (lf 8560262109091584475156) (lf 843875) (lf 843875)) (node (lf 3162383) (lf 1153043562746331192) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 98967589650476) (lf 11745468587) (lf 11745468587)) (node (lf 13893214411) (lf 846777894411108364) (lf 13893214411) (lf 13893214411)) (node (lf 16175177901) (lf 7010555466210603302938) (lf 16175177901) (lf 16175177901))) (node (node (lf 13624270987) (lf 3408255) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 16643981402) (lf 1450033) (lf 1450033)) (node (lf 1761491) (lf 720654011073822734) (lf 1761491) (lf 1761491)) (node (lf 2056439) (lf 1044938478381236256) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 963864887183458348) (lf 12013756563) (lf 12013756563)) (node (lf 12013854871) (lf 1117019159478976602) (lf 12013854871) (lf 12013854871)) (node (lf 1777817) (lf 8117288049742616723476) (lf 1777817) (lf 1777817)) (node (lf 1153060609606779068) (lf 1044938479454978096) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1318945) (lf 1135043454465704056) (lf 1318945) (lf 1318945)) (node (lf 3825606689) (lf 8117206980551277395980) (lf 3825606689) (lf 3825606689)) (node (lf 135805324288199) (lf 7231844335302459260950) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326231) (lf 127555966140496) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1351813) (lf 3490139) (lf 1351813) (lf 1351813)) (node (lf 97318390292645) (lf 11677679662) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939107644646129676) (lf 8117423153333391573004) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735087) (lf 999902481704796186) (lf 8523735087) (lf 8523735087))) (node (node (lf 918813498284261508) (lf 8926216220) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132503030833297) (lf 783720899202629676) (lf 132503030833297) (lf 132503030833297)) (node (lf 120960776290452) (lf 1153022669206519822) (lf 120960776290452) (lf 120960776290452)) (node (lf 7986798679) (lf 8560181050895361425440) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429659287) (lf 1116988373152940039) (lf 14429659287) (lf 14429659287)) (node (lf 8120639513) (lf 1130504671874973722) (lf 8120639513) (lf 8120639513)) (node (lf 1810637) (lf 1153018271562596372) (lf 1810637) (lf 1810637)) (node (lf 9445881521099734106334) (lf 8191345257408394657840) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10773132750418941878276) (lf 837764092583575580) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 945866985711370435) (lf 1153002877862707212) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 13282196222757367775272) (lf 7969822184643240591382) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3227943) (lf 8191327250706466537534) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598021) (lf 3391851) (lf 598021) (lf 598021)) (node (lf 8707709976289488486564) (lf 112162668904506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523106831) (lf 8191345237617185357836) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722499121) (lf 1153040262198132762) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 927837190347636870) (lf 12483354682) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12550824099) (lf 7896134300734210031662) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 1153042460416114702) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496542763149099064) (lf 1153012775078117412) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12416393367) (lf 963882476215304197) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559963) (lf 1130525563267301412) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967087321) (lf 7969849205141493235732) (lf 14967087321) (lf 14967087321)) (node (lf 3326211) (lf 8560145035292481929272) (lf 3326211) (lf 3326211))) (node (node (lf 127005338427555) (lf 1144016568389681180) (lf 127005338427555) (lf 127005338427555)) (node (lf 98530627489893313900199942) (lf 693631313797922828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909421) (lf 891795194960723990) (lf 909421) (lf 909421)) (node (lf 3522869) (lf 1153042464039993412) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 90119) (lf 3342661) (lf 1153042465382170712) (lf 90119)) (node (lf 12416524453) (lf 126450683035676) (lf 12416524453) (lf 12416524453)) (node (lf 7047094345) (lf 7010510422517748121612) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 720660608143589402) (lf 1663147) (lf 1663147))) (node (node (lf 1646761) (lf 3539321) (lf 1646761) (lf 1646761)) (node (lf 131404458762415) (lf 131955220676686) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843434513) (lf 1153003977508569102) (lf 62127843434513) (lf 62127843434513)) (node (lf 974965) (lf 828750297735561248) (lf 974965) (lf 974965))) (node (node (lf 1543675923) (lf 16644087928) (lf 1543675923) (lf 1543675923)) (node (lf 846776247694688404) (lf 9372026965513663807564) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1549287205854838808) (lf 8117261028144852451348) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2056379) (lf 828759093828583472) (lf 2056379) (lf 2056379))) (node (node (lf 18143888236557) (lf 1117010364258517078) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523341883) (lf 1130525567025397852) (lf 8523341883) (lf 8523341883)) (node (lf 15906414757) (lf 1153042460818767892) (lf 15906414757) (lf 15906414757)) (node (lf 3293455) (lf 999903583498125374) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335435) (lf 3342673) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 117659287601196) (lf 11745452195) (lf 11745452195)) (node (lf 13893197963) (lf 8117396131735627300876) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 1153018271965249562) (lf 16980484301) (lf 16980484301))) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 3288719401) (lf 136354877866086) (lf 3288719401) (lf 3288719401)) (node (lf 14430134419) (lf 1153009475066789902) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 8117423164328507850784) (lf 2056371) (lf 2056371))) (node (node (lf 83417800140907063963435012) (lf 1080958476085460999) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16577257623) (lf 1130488178260787212) (lf 16577257623) (lf 16577257623)) (node (lf 104576584825608357357961290) (lf 6493992585651732906004) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902529086) (lf 8117423173124600873008) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805772432) (lf 11677319196) (lf 10805772432) (lf 10805772432)) (node (lf 1441185969377509408) (lf 5682263784414951669772) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 135805189808295) (lf 8191075027137100775446) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375389) (lf 140751985410136) (lf 3375389) (lf 3375389)))) (node (node (node (lf 188423) (lf 3277149) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 138550143057966) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 8117450174931155845132) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194319) (lf 8191210137324945391642) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 138547391594524) (lf 1171471) (lf 1171471)) (node (lf 1080961229026328720) (lf 9371729710346070769708) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1761367) (lf 140750105985038) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 999887084515360800) (lf 2040055) (lf 2040055))) (node (node (lf 1677910037) (lf 1035926879268028468) (lf 1677910037) (lf 1677910037)) (node (lf 16711622837) (lf 1130524463084568602) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 7969822183543728963604) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 1153049059767681072) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99517413531813) (lf 837768490630152220) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459208065542299652) (lf 846759202713157644) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 15638257833) (lf 882808891124514838) (lf 15638257833) (lf 15638257833)) (node (lf 3162411) (lf 1153043563148984382) (lf 3162411) (lf 3162411)))) (node (node (node (lf 598041) (lf 3375473) (lf 598041) (lf 598041)) (node (lf 8707709976289488437388) (lf 126456320278586) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364581849158054887438) (lf 5682263785514463297550) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488510795824) (lf 1153043560733065242) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473615) (lf 13825515598) (lf 3288473615) (lf 3288473615)) (node (lf 11363716797751741530148) (lf 8855401021365870575662) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122609976631447) (lf 6789077440436839301140) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775456441) (lf 8117396144929766834212) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14563877013) (lf 1080976068271767557) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029098) (lf 138001327194160) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967054497) (lf 8117450179329202356244) (lf 14967054497) (lf 14967054497)) (node (lf 3383707) (lf 7969885253729721565240) (lf 3383707) (lf 3383707))) (node (node (lf 1384489) (lf 1080976068271767580) (lf 1384489) (lf 1384489)) (node (lf 127008023044291) (lf 1153006176397639692) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 999881586957221910) (lf 892971) (lf 892971)) (node (lf 3391803) (lf 999907975236288582) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286731) (lf 3260743) (lf 1153049062720471132) (lf 286731)) (node (lf 15637881001) (lf 139646433181724) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 846773496364531724) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 8560009910810986151962) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812045835) (lf 3391869) (lf 1812045835) (lf 1812045835)) (node (lf 105015105872015) (lf 14362034262) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396576851988690042896) (lf 7010456380421731205134) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007735) (lf 1153022670414479392) (lf 1007735) (lf 1007735))) (node (node (lf 5570224147) (lf 16912449543) (lf 5570224147) (lf 5570224147)) (node (lf 12819308711) (lf 9298122896727891165262) (lf 12819308711) (lf 12819308711)) (node (lf 1549304248486395928) (lf 6493974571253223391252) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1711436586065756252) (lf 1153022671488221232) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 51129237069837) (lf 131950321729626) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325103) (lf 5682236762817187397644) (lf 12819325103) (lf 12819325103)) (node (lf 15839297700) (lf 6493947550754970746902) (lf 15839297700) (lf 15839297700)) (node (lf 3227925) (lf 990899682778251332) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597603) (lf 3227993) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 136350985551916) (lf 12550758539) (lf 12550758539)) (node (lf 42336231399437) (lf 882808890453426188) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211047) (lf 7969822186842263846938) (lf 7584211047) (lf 7584211047))) (node (node (lf 80999653353768227677749252) (lf 229381) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583703081) (lf 138554572243056) (lf 7583703081) (lf 7583703081)) (node (lf 14832787653) (lf 6789194530728616263694) (lf 14832787653) (lf 14832787653)) (node (lf 8121131061) (lf 882793493264105504) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268876947) (lf 1144008871808172039) (lf 10268876947) (lf 10268876947)) (node (lf 1107986675349635222) (lf 1130524462279262222) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 104576584825607806998102042) (lf 1153012774004375572) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358953199) (lf 8117450194722365145136) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11208532131) (lf 13825064988) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 846758103201513484) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720617126) (lf 8191093041535610290198) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3244321) (lf 1044957171957956702) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (node (lf 130304007577765) (lf 113261777895476) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062962225558880396) (lf 8191246158425383026700) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911023) (lf 8117459189826991996954) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961593105863934074886) (lf 11677319173) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3959857203) (lf 9298077842039919706156) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 7969885230639977381902) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 8560262115688654241824) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797333) (lf 963872583764852794) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 138001327063072) (lf 1531963) (lf 1531963)) (node (lf 69825364418639) (lf 1153022669609173012) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249067257) (lf 999902483718062136) (lf 17249067257) (lf 17249067257))) (node (node (lf 1368103) (lf 1080962874132037660) (lf 1368103) (lf 1368103)) (node (lf 13758963909) (lf 8559964867118130970636) (lf 13758963909) (lf 13758963909)) (node (lf 16712081641) (lf 990895282181603350) (lf 16712081641) (lf 16712081641)) (node (lf 3457325) (lf 1153030369411907652) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1253511) (lf 3482023) (lf 1253511) (lf 1253511)) (node (lf 34637904994343) (lf 139650460008506) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609439694991) (lf 6789068429939049660430) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192074417) (lf 8117315077937450762272) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5435957261) (lf 14362386518) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447603) (lf 8855364995867386429492) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804653068439) (lf 7969669061156398088212) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303956054201) (lf 1153042461892509732) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7969822190145161576596) (lf 1117004866700378188) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227823600260169882) (lf 101161714188344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248788641) (lf 8560181044298291658772) (lf 17248788641) (lf 17248788641)) (node (lf 3260681) (lf 990893079265935416) (lf 3260681) (lf 3260681))) (node (node (lf 7046766631) (lf 963883575726948380) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 7010483400919983849484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811083) (lf 1153040261929697302) (lf 811083) (lf 811083)) (node (lf 3522875) (lf 1153042464174211142) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 1135043453861691420) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 8117360102938608271372) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 8117315074638915878938) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476770955) (lf 3506557) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 138552827412566) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 6493974567954688507918) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 103364831084576) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 17046683655) (lf 14161191059) (lf 14161191059)) (node (lf 16577405095) (lf 1117010363385856086) (lf 16577405095) (lf 16577405095)) (node (lf 16711885015) (lf 7231844334202947633172) (lf 16711885015) (lf 16711885015)) (node (lf 141304224522429) (lf 103365904826416) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51129237020685) (lf 139646903238746) (lf 51129237020685) (lf 51129237020685)) (node (lf 139650796044462) (lf 6789041407241773760524) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563847118798886) (lf 8191048005539336503318) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211543) (lf 999907981544636486) (lf 3211543) (lf 3211543)))) (node (node (node (lf 303109) (lf 3359067) (lf 303109) (lf 303109)) (node (lf 11068262641749675245580) (lf 102266258800686) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 51132458639373) (lf 999902480765272076) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735143) (lf 882808891392950298) (lf 8523735143) (lf 8523735143))) (node (node (lf 95117487743115) (lf 94560953008133) (lf 95117487743115) (lf 95117487743115)) (node (lf 132503030849709) (lf 139654889193596) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832836757) (lf 1153018271159943182) (lf 14832836757) (lf 14832836757)) (node (lf 8121147495) (lf 891800692518862880) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 95666437832750) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 1130524462681915412) (lf 3825639449) (lf 3825639449)) (node (lf 68725718605853) (lf 792714903646765076) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304358887615) (lf 990888681219424304) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 801734203301724323) (lf 16107044892) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 14161584323) (lf 666609716033650700) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755017) (lf 8191147084731138834454) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195173) (lf 990896377800818750) (lf 3195173) (lf 3195173)))) (node (node (node (lf 204807) (lf 3424615) (lf 204807) (lf 204807)) (node (lf 103915460010125) (lf 131953475846196) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 140746884251660) (lf 1695823) (lf 1695823)) (node (lf 9372026984762097385646) (lf 999883785980477466) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 783705509597364358) (lf 12080021509) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170899) (lf 9372026947921477763116) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 140747018469390) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66527500640313) (lf 1153042461624074272) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972959257) (lf 1116994970222804999) (lf 5972959257) (lf 5972959257)) (node (lf 11585104749883086422042) (lf 1130531060557086752) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114587351) (lf 999902481302142996) (lf 17114587351) (lf 17114587351)) (node (lf 17249050865) (lf 855785089639366712) (lf 17249050865) (lf 17249050865))) (node (node (lf 11745435815) (lf 963872580610506780) (lf 11745435815) (lf 11745435815)) (node (lf 47834058006599) (lf 6789095450437302304780) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016041) (lf 8117423158830949711894) (lf 16712016041) (lf 16712016041)) (node (lf 3211569) (lf 1044942872669454404) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1253509) (lf 3391859) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169894) (lf 126457528238156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978770998051014) (lf 8191020979543525720078) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 141303419347121) (lf 792721500716531744) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9731956877) (lf 737287) (lf 9731956877) (lf 9731956877)) (node (lf 99517816152213) (lf 9150512904345811009594) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 5903651739295679725588) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315055288) (lf 855787294433984550) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10404368996933625331722) (lf 1035941172919189582) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 139100905971885) (lf 138003608993886) (lf 139100905971885) (lf 139100905971885)) (node (lf 1153043565163249824) (lf 1044916484390387732) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3195149) (lf 1153040264211398712) (lf 3195149) (lf 3195149))) (node (node (lf 3825606697) (lf 1117005965339246620) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 7969714092754625363980) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 8560289131788860375062) (lf 1958125) (lf 1958125)) (node (lf 3408193) (lf 1044953867785797712) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 140752387293264) (lf 155653)) (node (lf 12416524455) (lf 1117010363385823260) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 6493992581253686394892) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 846764701210902554) (lf 1958091) (lf 1958091))) (node (node (lf 1646737) (lf 3408249) (lf 1646737) (lf 1646737)) (node (lf 97318524477583) (lf 117661569302606) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523156041) (lf 7305586271203111387150) (lf 44535523156041) (lf 44535523156041)) (node (lf 1153054011731837104) (lf 846777895753285664) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 11879587985) (lf 16107217008) (lf 11879587985) (lf 11879587985)) (node (lf 846777897163571364) (lf 9298086866831360507980) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 66526426882121) (lf 7305604288900155785236) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007675) (lf 846777896827027504) (lf 1007675) (lf 1007675))) (node (node (lf 102264984453258) (lf 1035945570965700694) (lf 102264984453258) (lf 102264984453258)) (node (lf 138551150149804) (lf 138003608223824) (lf 138551150149804) (lf 138551150149804)) (node (lf 15906709701) (lf 1153040261795479572) (lf 15906709701) (lf 15906709701)) (node (lf 3211535) (lf 1153049060304551992) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138823) (lf 3211601) (lf 1138823) (lf 1138823)) (node (lf 11611234467) (lf 102266124582956) (lf 11611234467) (lf 11611234467)) (node (lf 13758980291) (lf 7010591487311040937996) (lf 13758980291) (lf 13758980291)) (node (lf 2072813) (lf 792718202181648410) (lf 2072813) (lf 2072813))) (node (node (lf 11476885643) (lf 3441023) (lf 11476885643) (lf 11476885643)) (node (lf 26941189365801) (lf 16912449626) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728707) (lf 8117288046444081840142) (lf 1728707) (lf 1728707)) (node (lf 2023635) (lf 140750106132512) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 1035922481221517356) (lf 14161240211) (lf 14161240211)) (node (lf 12819161239) (lf 1135039055815114842) (lf 12819161239) (lf 12819161239)) (node (lf 16711884953) (lf 8191075026037589147668) (lf 16711884953) (lf 16711884953)) (node (lf 1139548160517701820) (lf 140750106263600) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 2214830105) (lf 1144050653250650117) (lf 2214830105) (lf 2214830105)) (node (lf 175926021652528) (lf 8190993956846249820172) (lf 175926021652528) (lf 175926021652528)) (node (lf 135805324288167) (lf 720658409120333846) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162395) (lf 17181409360) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1613957) (lf 3539291) (lf 1613957) (lf 1613957)) (node (lf 103915728511147) (lf 126455514972206) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 8191210129628363997196) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 1044938477978583066) (lf 7449731119) (lf 7449731119))) (node (node (lf 7527046280383705464964) (lf 131948911755269) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 797232803100295312) (lf 8486285994806401679404) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118761350267028) (lf 855787292823371790) (lf 118761350267028) (lf 118761350267028)) (node (lf 17114800375) (lf 1153030366995988512) (lf 17114800375) (lf 17114800375))) (node (node (lf 14429642899) (lf 1135002772535476270) (lf 14429642899) (lf 14429642899)) (node (lf 11511308765289616048152) (lf 138001327013914) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 2072797) (lf 846777894947979284) (lf 2072797) (lf 2072797)) (node (lf 9445881521099734106302) (lf 8560280138883256778800) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 99517413499043) (lf 94564040146972) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 5682272791614206427148) (lf 1613893) (lf 1613893)) (node (lf 16175145191) (lf 8117396137233185439766) (lf 16175145191) (lf 16175145191)) (node (lf 3260711) (lf 1153040264614051902) (lf 3260711) (lf 3260711)))) (node (node (node (lf 335889) (lf 3457387) (lf 335889) (lf 335889)) (node (lf 8707655931444491223180) (lf 113262180548666) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784527) (lf 1153042460281896972) (lf 52232238784527) (lf 52232238784527)) (node (lf 62129454063665) (lf 8191345245313766752282) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187857) (lf 13690830853) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 927837186790375470) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 1153043559927758862) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956300009) (lf 846773497975144484) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14563877015) (lf 963882479369502796) (lf 14563877015) (lf 14563877015)) (node (lf 103916399648923) (lf 91266109538342) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248805085) (lf 8117423157731438084116) (lf 17248805085) (lf 17248805085)) (node (lf 3416479) (lf 1153025970560024632) (lf 3416479) (lf 3416479))) (node (node (lf 15503515811) (lf 927853678659469340) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768226848774) (lf 7969687071156861091852) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893027) (lf 8117459187627968741398) (lf 893027) (lf 893027)) (node (lf 3309881) (lf 1153043563551637572) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 155655) (lf 3162439) (lf 1153043564893814872) (lf 155655)) (node (lf 15637749925) (lf 131948912263196) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 8117315066942334484492) (lf 7047159881) (lf 7047159881)) (node (lf 1126030764565676202) (lf 7969714100451206758426) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 7379454317793767374980) (lf 3187075) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131403519221903) (lf 136353267253326) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418185) (lf 6125012664882062114830) (lf 62127843418185) (lf 62127843418185)) (node (lf 958563) (lf 7969822190140798730272) (lf 958563) (lf 958563))) (node (node (lf 1812111379) (lf 16644104312) (lf 1812111379) (lf 1812111379)) (node (lf 846777897163456660) (lf 9372062994310682837068) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1549304248486510616) (lf 8191048004439824875540) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2072701) (lf 7969822198936891752496) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521691) (lf 1135024762768031830) (lf 51129505521691) (lf 51129505521691)) (node (lf 8523341871) (lf 140754334482524) (lf 8523341871) (lf 8523341871)) (node (lf 15839592644) (lf 8560289130689348747284) (lf 15839592644) (lf 15839592644)) (node (lf 3326223) (lf 140750240579646) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 11543461932) (lf 12550791339) (lf 12550791339)) (node (lf 927853687049044106) (lf 8191183108030599725068) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16980484269) (lf 846777895350632474) (lf 16980484269) (lf 16980484269))) (node (node (lf 42333143932939) (lf 1105925) (lf 42333143932939) (lf 42333143932939)) (node (lf 7583703087) (lf 138553901154406) (lf 7583703087) (lf 7583703087)) (node (lf 14832836819) (lf 846767998940528654) (lf 14832836819) (lf 14832836819)) (node (lf 1728691) (lf 8191210140623480274976) (lf 1728691) (lf 1728691))) (node (node (lf 10182728842672787832836) (lf 1116987273641295877) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 855785096216887446) (lf 138001326899212) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 104576584825608357357961242) (lf 8117306064141126238228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902398014) (lf 8191210149419573297200) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2617548835) (lf 12080021532) (lf 2617548835) (lf 2617548835)) (node (lf 175925618933792) (lf 5903624713299868942348) (lf 175925618933792) (lf 175925618933792)) (node (lf 1108016365787996358) (lf 8560009908611962896406) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3490077) (lf 999920076172542044) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3342685) (lf 319495) (lf 319495)) (node (lf 103915460059277) (lf 139649654702126) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960629901) (lf 8191237151226128269324) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194287) (lf 1153025968546758682) (lf 16175194287) (lf 16175194287))) (node (node (lf 9961448974183116652550) (lf 139646903238684) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1080961229026295952) (lf 8855247897879028072492) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232775721043) (lf 8117423154432903200782) (lf 52232775721043) (lf 52232775721043)) (node (lf 17114783975) (lf 1044923081460154400) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797335) (lf 1080962875541815348) (lf 2214797335) (lf 2214797335)) (node (lf 16711622825) (lf 1130525562596212762) (lf 16711622825) (lf 16711622825)) (node (lf 52232909938767) (lf 8117396136133673811988) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304359002361) (lf 855787295641944120) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11611218085) (lf 918833285130780700) (lf 11611218085) (lf 11611218085)) (node (lf 13758931139) (lf 7305586270103599759372) (lf 13758931139) (lf 13758931139)) (node (lf 136905372803303) (lf 891816090379272214) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375405) (lf 1153049060707205182) (lf 3375405) (lf 3375405)))) (node (node (node (lf 598057) (lf 3408241) (lf 598057) (lf 598057)) (node (lf 1433647) (lf 131953878499386) (lf 1433647) (lf 1433647)) (node (lf 100949364644899552838074382) (lf 5903624714399380570126) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312605488242360368) (lf 1153049058291286042) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5435957263) (lf 13825064967) (lf 5435957263) (lf 5435957263)) (node (lf 11363716797751741530132) (lf 1080959575597465646) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 118211661586583) (lf 846759203250028564) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775325369) (lf 1153022670682914852) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416458905) (lf 1080976069681348684) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029082) (lf 1130524464560963632) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248805025) (lf 891794095449096212) (lf 17248805025) (lf 17248805025)) (node (lf 3178761) (lf 8117459206319666413624) (lf 3178761) (lf 3178761))) (node (node (lf 2751782949) (lf 1117004865827602460) (lf 2751782949) (lf 2751782949)) (node (lf 127008023109831) (lf 6493974566855176880140) (lf 127008023109831) (lf 127008023109831)) (node (lf 909411) (lf 1044917583902015510) (lf 909411) (lf 909411)) (node (lf 3440955) (lf 140750776565830) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 1153049062854688862) (lf 548875)) (node (lf 1400875) (lf 1135033558256893980) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 7231916387398939181068) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 1153009475872096282) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812062219) (lf 3416479) (lf 1812062219) (lf 1812062219)) (node (lf 131403384938639) (lf 126458199326806) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716465226540220432) (lf 8117261024846317568014) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974947) (lf 855787294031331360) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 16912539772) (lf 10134659219) (lf 10134659219)) (node (lf 12819308695) (lf 1117005965339344974) (lf 12819308695) (lf 12819308695)) (node (lf 1777879) (lf 6789122476433113088020) (lf 1777879) (lf 1777879)) (node (lf 1711436586065690716) (lf 855787295105073200) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 18143888187405) (lf 136347495645189) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325179) (lf 5903597691702104670220) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 693636811356061718) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 999906882033008708) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 138550008840236) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132727140421) (lf 103363488907276) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523751535) (lf 8117396139432208695322) (lf 8523751535) (lf 8523751535))) (node (node (lf 81000833945388945089052676) (lf 1089564) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583703057) (lf 139654083887216) (lf 7583703057) (lf 7583703057)) (node (lf 14832787605) (lf 846773496498749454) (lf 14832787605) (lf 14832787605)) (node (lf 8389566517) (lf 7969876233336327274528) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147925139) (lf 918829990421299246) (lf 12147925139) (lf 12147925139)) (node (lf 1107989974287171734) (lf 140754333843470) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1810525) (lf 6789194534027151147028) (lf 1810525) (lf 1810525)) (node (lf 141304358953183) (lf 1153029268558086192) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 11476967587) (lf 14362001436) (lf 11476967587) (lf 11476967587)) (node (lf 5570617411) (lf 7010429357724455305228) (lf 5570617411) (lf 5570617411)) (node (lf 1908841) (lf 8191102048734865047574) (lf 1908841) (lf 1908841)) (node (lf 3277089) (lf 140752388063326) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1368199) (lf 3342687) (lf 1368199) (lf 1368199)) (node (lf 103915728511117) (lf 117659824472116) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062970472097464460) (lf 1153030365653811212) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718415) (lf 8191246166121964421146) (lf 17114718415) (lf 17114718415))) (node (node (lf 113809185431691) (lf 11678031918) (lf 113809185431691) (lf 113809185431691)) (node (lf 1482931) (lf 8855401020266358947884) (lf 1482931) (lf 1482931)) (node (lf 48934106488855) (lf 8117459183229922230286) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023655) (lf 1153040262600785952) (lf 2023655) (lf 2023655))) (node (node (lf 3825410069) (lf 1080966174076698682) (lf 3825410069) (lf 3825410069)) (node (lf 11585104751532957909034) (lf 137999447359520) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1576329145188302926) (lf 103364025778196) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 17249067249) (lf 140750106329144) (lf 17249067249) (lf 17249067249))) (node (node (lf 10846892702916925472774) (lf 1135006070465789980) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1646789) (lf 1153003977374351372) (lf 1646789) (lf 1646789)) (node (lf 16175145161) (lf 999902481436360726) (lf 16175145161) (lf 16175145161)) (node (lf 3506477) (lf 972885277557784644) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1384583) (lf 3506545) (lf 1384583) (lf 1384583)) (node (lf 26941189316623) (lf 113263388508236) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439662223) (lf 846758103335731214) (lf 122609439662223) (lf 122609439662223)) (node (lf 141303419363505) (lf 1153012774809681952) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288604689) (lf 14362402902) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740181) (lf 9150548929844295155764) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 8117243013746342936596) (lf 135804116066455) (lf 135804116066455)) (node (lf 136904835801273) (lf 846773498109362214) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 1135019265209892940) (lf 1269787) (lf 1269787)) (node (lf 103916399665325) (lf 1130524465097834552) (lf 103916399665325) (lf 103916399665325)) (node (lf 17248755873) (lf 1153030366190682132) (lf 17248755873) (lf 17248755873)) (node (lf 3293449) (lf 140749837041720) (lf 3293449) (lf 3293449))) (node (node (lf 3288670245) (lf 113255738097692) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489772093574) (lf 7231844329804901122060) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811051) (lf 8191345243114743496726) (lf 811051) (lf 811051)) (node (lf 3309887) (lf 1153043563685855302) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 1138821) (lf 1138821)) (node (lf 3959775267) (lf 1144050653250650140) (lf 3959775267) (lf 3959775267)) (node (lf 5302231115) (lf 8191147079233580695564) (lf 5302231115) (lf 5302231115)) (node (lf 1974509) (lf 1153012774407028762) (lf 1974509) (lf 1974509))) (node (node (lf 13624254603) (lf 3539325) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 139652339056726) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 6789122473134578204686) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 972880884343177248) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 17046757502) (lf 10403111059) (lf 10403111059)) (node (lf 16577405079) (lf 1135024762163773526) (lf 16577405079) (lf 16577405079)) (node (lf 14564384921) (lf 7305631310497920057364) (lf 14564384921) (lf 14564384921)) (node (lf 139104127525053) (lf 972880885416919088) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10478164982626875818004) (lf 1080990363332509798) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 4228325425) (lf 846754804666581004) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563297027211302) (lf 1153006177068728342) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227927) (lf 140750777450566) (lf 3227927) (lf 3227927)))) (node (node (node (lf 565253) (lf 3391835) (lf 565253) (lf 565253)) (node (lf 11068532859376786292772) (lf 112161863598126) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344827939109294114947140) (lf 140750105968652) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927759) (lf 103364428431386) (lf 7449927759) (lf 7449927759))) (node (node (lf 112711552835723) (lf 98959536390149) (lf 112711552835723) (lf 112711552835723)) (node (lf 132503030849705) (lf 6641611587432091074604) (lf 132503030849705) (lf 132503030849705)) (node (lf 14564237461) (lf 7010591488410552565774) (lf 14564237461) (lf 14564237461)) (node (lf 8121147479) (lf 7969885240535582031904) (lf 8121147479) (lf 8121147479))) (node (node (lf 1252013892092182534) (lf 1035923580733145134) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 8120639541) (lf 140754333892628) (lf 8120639541) (lf 8120639541)) (node (lf 68725718491165) (lf 7969786154746709934100) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304358756543) (lf 140749300170800) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1351717) (lf 16643981340) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 7969660049559096819724) (lf 13624729795) (lf 13624729795)) (node (lf 66527500754985) (lf 1153018271696814102) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260709) (lf 999903577189777470) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335879) (lf 3457383) (lf 335879) (lf 335879)) (node (lf 130304812884133) (lf 136351522422836) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523139655) (lf 8117540246923703418892) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 140747823775770) (lf 1974385) (lf 1974385))) (node (node (lf 927820697673220230) (lf 12080685108) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1532083) (lf 8855274920576303972398) (lf 1532083) (lf 1532083)) (node (lf 119311441748119) (lf 8117540248023215046670) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466164312) (lf 8560289137286418513952) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5973155865) (lf 1135009369605242938) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124557991190806554) (lf 140754333990944) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114587343) (lf 1044938477575929876) (lf 17114587343) (lf 17114587343)) (node (lf 17249018097) (lf 7969849224932702535736) (lf 17249018097) (lf 17249018097))) (node (node (lf 127005338443943) (lf 102260621656092) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630151028807) (lf 846761401736445964) (lf 56630151028807) (lf 56630151028807)) (node (lf 136905372803273) (lf 8191210135125922136086) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309873) (lf 140750642348100) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384581) (lf 3424627) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169870) (lf 131955086458956) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 999912930287337614) (lf 8559955861018387841038) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 141303419314353) (lf 7969786161343779700768) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10805715087) (lf 1106010) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447589) (lf 9298239979323086733370) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 6493947549655459119124) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1121531562716496056) (lf 140750106181670) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10404369013426299748362) (lf 1080977169192976462) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 103916332548268) (lf 17181925564) (lf 103916332548268) (lf 103916332548268)) (node (lf 140752388325536) (lf 140747421122580) (lf 140752388325536) (lf 140752388325536)) (node (lf 3244301) (lf 8191345261806441168952) (lf 3244301) (lf 3244301))) (node (node (lf 7046832169) (lf 1135020364117164060) (lf 7046832169) (lf 7046832169)) (node (lf 5436416071) (lf 8117288045344570212364) (lf 5436416071) (lf 5436416071)) (node (lf 2056429) (lf 1153043560464629782) (lf 2056429) (lf 2056429)) (node (lf 3473729) (lf 140751984590928) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 140753058463824) (lf 286725)) (node (lf 15637749927) (lf 1135024762163740700) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 7231862344203410636812) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 7010483408616565243930) (lf 1958059) (lf 1958059))) (node (node (lf 1384601) (lf 3424633) (lf 1384601) (lf 1384601)) (node (lf 131403519221927) (lf 13825163342) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843434573) (lf 8117243010447808053262) (lf 62127843434573) (lf 62127843434573)) (node (lf 1153054011731804336) (lf 7010591498306157215776) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 792721505079378060) (lf 16107233392) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 846777897163571348) (lf 9298122895628379537484) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 66526426882073) (lf 693635711844433940) (lf 66526426882073) (lf 66526426882073)) (node (lf 2072827) (lf 7010591507102250238000) (lf 2072827) (lf 2072827))) (node (node (lf 102264984453258) (lf 1080981567239487574) (lf 102264984453258) (lf 102264984453258)) (node (lf 1564735) (lf 17181925456) (lf 1564735) (lf 1564735)) (node (lf 15906709669) (lf 8191345242015231868948) (lf 15906709669) (lf 15906709669)) (node (lf 3244303) (lf 104466221760574) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 112161729380396) (lf 12550774955) (lf 12550774955)) (node (lf 13758980235) (lf 828739302619283468) (lf 13758980235) (lf 13758980235)) (node (lf 1941709) (lf 8117360110635189665818) (lf 1941709) (lf 1941709))) (node (node (lf 13624369291) (lf 3473791) (lf 13624369291) (lf 13624369291)) (node (lf 3288719405) (lf 17046683738) (lf 3288719405) (lf 3288719405)) (node (lf 1728659) (lf 8191075022739054264334) (lf 1728659) (lf 1728659)) (node (lf 2023603) (lf 855771895499833376) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 1035922479140667399) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577454247) (lf 1144050653250650202) (lf 16577454247) (lf 16577454247)) (node (lf 52233044189211) (lf 8560009907512451268628) (lf 52233044189211) (lf 52233044189211)) (node (lf 2089087) (lf 855780691592855600) (lf 2089087) (lf 2089087))) (node (node (lf 2214830097) (lf 1144050653250650119) (lf 2214830097) (lf 2214830097)) (node (lf 175926021652512) (lf 1152999579327774732) (lf 175926021652512) (lf 175926021652512)) (node (lf 128108608413863) (lf 7969714098252183502870) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195163) (lf 990910677894529112) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3178845) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 131953073193006) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 1153025967607234572) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194343) (lf 140750106083354) (lf 16175194343) (lf 16175194343))) (node (node (lf 918828891447050372) (lf 131948911755271) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080961229026328744) (lf 9150368781461153497132) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 120960373522580) (lf 990895281644732430) (lf 120960373522580) (lf 120960373522580)) (node (lf 16712130791) (lf 972865486348484640) (lf 16712130791) (lf 16712130791))) (node (node (lf 963853893275631750) (lf 1144009971790233646) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622761) (lf 1130511268944838682) (lf 12416622761) (lf 12416622761)) (node (lf 16980353229) (lf 7010591491709087449108) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099733975230) (lf 1153042462697816112) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11611185315) (lf 95663551791132) (lf 11611185315) (lf 11611185315)) (node (lf 11953832472922519257092) (lf 5903633720499123699724) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16712016103) (lf 8191183113528157863958) (lf 16712016103) (lf 16712016103)) (node (lf 3309863) (lf 8191345265104976052286) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598033) (lf 3539307) (lf 598033) (lf 598033)) (node (lf 8707709976289488486540) (lf 117660227125306) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232104501263) (lf 1153043559793541132) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510992464) (lf 8560280126788628873242) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1140973581) (lf 13691314252) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 8486430111093989425198) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 1153049057485979662) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956299993) (lf 8117360116132747804708) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10805780629) (lf 112159112249420) (lf 10805780629) (lf 10805780629)) (node (lf 103916399583387) (lf 1130524463889874982) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967087265) (lf 8191210134026410508308) (lf 14967087265) (lf 14967087265)) (node (lf 3514795) (lf 8117450199120411656248) (lf 3514795) (lf 3514795))) (node (node (lf 15503581351) (lf 963882476215304220) (lf 15503581351) (lf 15503581351)) (node (lf 118211393167559) (lf 8117261023746805940236) (lf 118211393167559) (lf 118211393167559)) (node (lf 1007725) (lf 8191246163922941165590) (lf 1007725) (lf 1007725)) (node (lf 3326265) (lf 972886377069412422) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 548871) (lf 3211591) (lf 8560289170271767347292) (lf 548871)) (node (lf 12416589993) (lf 136347495645212) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 1153012773467504652) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 8117288053041151606810) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 138552290541646) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418129) (lf 6789095451536813932558) (lf 62127843418129) (lf 62127843418129)) (node (lf 958547) (lf 8117396142730743578656) (lf 958547) (lf 958547))) (node (node (lf 5570207763) (lf 16912449541) (lf 5570207763) (lf 5570207763)) (node (lf 12819308723) (lf 8855401038958056620110) (lf 12819308723) (lf 12819308723)) (node (lf 12691900403601495359512) (lf 8559982885914686996500) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14020088513050675347548) (lf 8117396151526836600880) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15944730714125) (lf 1144031961552699397) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705583) (lf 140754334498910) (lf 69823216705583) (lf 69823216705583)) (node (lf 15839592612) (lf 1153043560330412052) (lf 15839592612) (lf 15839592612)) (node (lf 3178773) (lf 107764756643908) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3178841) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 126455380754476) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 1153022669072302092) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 7010591495007622332442) (lf 15906480301) (lf 15906480301))) (node (node (lf 24740957921293) (lf 126452763508743) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288703017) (lf 139653412798566) (lf 3288703017) (lf 3288703017)) (node (lf 14564352197) (lf 747675608838094862) (lf 14564352197) (lf 14564352197)) (node (lf 137455463973042) (lf 1153025968949411872) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 10182836929063844724740) (lf 1135001673023848492) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107989974287270054) (lf 1130524462145044492) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 104576584825608357357895706) (lf 6494001592850987663380) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544365527102) (lf 1153025970023153712) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2886000675) (lf 12482723868) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 6493920523659648335884) (lf 1597507) (lf 1597507)) (node (lf 1108016365787996326) (lf 1153009475603660822) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3178785) (lf 1044956072446328924) (lf 3178785) (lf 3178785)))) (node (node (node (lf 581639) (lf 3162463) (lf 581639) (lf 581639)) (node (lf 103915728511141) (lf 102266661453876) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062970472097464516) (lf 1153029266142167052) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718439) (lf 8117450182627737239578) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961593089371192508422) (lf 11543814188) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1080961228892078224) (lf 8855355984270085161004) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48934106587207) (lf 1153025967741452302) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783959) (lf 140748226428960) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410071) (lf 1116991671687872517) (lf 3825410071) (lf 3825410071)) (node (lf 16711622809) (lf 140754333941786) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451415) (lf 8191183112428646236180) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249067261) (lf 103366441697336) (lf 17249067261) (lf 17249067261))) (node (node (lf 12148121765) (lf 963869282075574300) (lf 12148121765) (lf 12148121765)) (node (lf 13758931139) (lf 8117243009348296425484) (lf 13758931139) (lf 13758931139)) (node (lf 132506789404873) (lf 103364159995926) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391789) (lf 891820483728162884) (lf 3391789) (lf 3391789)))) (node (node (node (lf 79791760605869320014184452) (lf 3441009) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189349415) (lf 136351925076026) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609439695047) (lf 6124985643284297842702) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577312604388730732592) (lf 846766900636844064) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214731789) (lf 13825531982) (lf 2214731789) (lf 2214731789)) (node (lf 11363716796102272647188) (lf 9298239972726016966702) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135804653068487) (lf 7010438369321756573716) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303956185305) (lf 103365099520036) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14563942553) (lf 1080976068271767559) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 140749300326448) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248788697) (lf 8117459186528457113620) (lf 17248788697) (lf 17248788697)) (node (lf 3211529) (lf 8191246182614638837816) (lf 3211529) (lf 3211529))) (node (node (lf 3288670247) (lf 1135019264605519900) (lf 3288670247) (lf 3288670247)) (node (lf 7896134315035445444742) (lf 6789122472035066576908) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909387) (lf 140747555340310) (lf 909387) (lf 909387)) (node (lf 3473723) (lf 8117540278809540624454) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286739) (lf 3375437) (lf 286739) (lf 286739)) (node (lf 3154485291) (lf 1135039055815114780) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 792710505600253964) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 8117306067439661121562) (lf 8389501005) (lf 8389501005))) (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 131955757547606) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716465226540187664) (lf 8191048001141289992206) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974931) (lf 882808891795603488) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 17046683653) (lf 10403094675) (lf 10403094675)) (node (lf 16577454265) (lf 1135020364117262414) (lf 16577454265) (lf 16577454265)) (node (lf 16711885015) (lf 846764700808249364) (lf 16711885015) (lf 16711885015)) (node (lf 14020088513050675347548) (lf 882808892869345328) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 51129505521685) (lf 136348368306266) (lf 51129505521685) (lf 51129505521685)) (node (lf 140200551866543) (lf 6124958620587021942796) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 7969687076654419230742) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326229) (lf 140750643232836) (lf 3326229) (lf 3326229)))) (node (node (node (lf 106501) (lf 3293529) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 139649520484396) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 972880883000999948) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211023) (lf 8191183115727181119514) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017446539126980612) (lf 229383) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494582086001678942224) (lf 138555109113976) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14161584277) (lf 792711605111881742) (lf 14161584277) (lf 14161584277)) (node (lf 2023543) (lf 8117450185926272122912) (lf 2023543) (lf 2023543))) (node (node (lf 12147957909) (lf 927837189676056622) (lf 12147957909) (lf 12147957909)) (node (lf 1107989973884518550) (lf 792714904921833492) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 68725718605901) (lf 846773496901402644) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304358953151) (lf 8191246178216592326704) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12013838499) (lf 737308) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 7231790286609372577804) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642343) (lf 846773497035620374) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326241) (lf 140753059151976) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 130304812916909) (lf 12080332852) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854107422429315212) (lf 990868890010124300) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718383) (lf 1153030366593335322) (lf 17114718383) (lf 17114718383))) (node (node (lf 113811198713999) (lf 11677319175) (lf 113811198713999) (lf 113811198713999)) (node (lf 12550840499) (lf 1080958476085837868) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 1153030365788028942) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023639) (lf 8191345248612301635616) (lf 2023639) (lf 2023639))) (node (node (lf 5972893717) (lf 1116994970222804997) (lf 5972893717) (lf 5972893717)) (node (lf 11585104751532957909018) (lf 1130524463487221792) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1576329145188270158) (lf 972880883537870868) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 141304224751857) (lf 7231979461982978293816) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 10847144904496058220550) (lf 1144013269854748700) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1679557) (lf 5903651734897633214476) (lf 1679557) (lf 1679557)) (node (lf 16175145129) (lf 1044938477710147606) (lf 16175145129) (lf 16175145129)) (node (lf 3522861) (lf 990899676335702084) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646727) (lf 3539313) (lf 1646727) (lf 1646727)) (node (lf 34637904994319) (lf 117661435084876) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532684431) (lf 7010429358823966933006) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419347177) (lf 6789194540624220913696) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5436088337) (lf 737285) (lf 5436088337) (lf 5436088337)) (node (lf 103915996995749) (lf 1116991671688183860) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061571270) (lf 8559964871516177481748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315186392) (lf 1153018272770555942) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 50029725442059) (lf 1144026463994478597) (lf 50029725442059) (lf 50029725442059)) (node (lf 139100906021045) (lf 1130525564609478712) (lf 139100906021045) (lf 139100906021045)) (node (lf 140752388325592) (lf 990873288056635412) (lf 140752388325592) (lf 140752388325592)) (node (lf 3326217) (lf 8117540271112959230008) (lf 3326217) (lf 3326217))) (node (node (lf 3825541157) (lf 1035941170838618140) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489704943750) (lf 7305631306099873546252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 614443) (lf 8560280124589605617686) (lf 614443) (lf 614443)) (node (lf 3350935) (lf 1153049061244076102) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 1204357) (lf 1204357)) (node (lf 3959775243) (lf 1144052852273938460) (lf 3959775243) (lf 3959775243)) (node (lf 6107537483) (lf 8560081960708442816524) (lf 6107537483) (lf 6107537483)) (node (lf 16980517101) (lf 6789194537325686030362) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403045515) (lf 3359103) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 15435874394) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107586627) (lf 846764700405596174) (lf 6107586627) (lf 6107586627)) (node (lf 679987) (lf 990895282852692000) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 783720902088310828) (lf 12013723795) (lf 12013723795)) (node (lf 12819259559) (lf 9298239994716249522262) (lf 12819259559) (lf 12819259559)) (node (lf 1777865) (lf 720657309608706068) (lf 1777865) (lf 1777865)) (node (lf 1153060609606910172) (lf 990895283926433840) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10478164982626875817996) (lf 1135033558861054054) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4228325409) (lf 7010402336126691033100) (lf 4228325409) (lf 4228325409)) (node (lf 131407277777095) (lf 6789122477532624715798) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277079) (lf 120958896275536) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155205) (lf 3440987) (lf 1155205) (lf 1155205)) (node (lf 11068532859376786292748) (lf 113261375242286) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100344827885064449117683724) (lf 855760900383555596) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927727) (lf 972880883940524058) (lf 7449927727) (lf 7449927727))) (node (node (lf 112711552868493) (lf 112155286536197) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849681) (lf 6862972516317008347180) (lf 132503030849681) (lf 132503030849681)) (node (lf 14832672917) (lf 828740402130911246) (lf 14832672917) (lf 14832672917)) (node (lf 8523800679) (lf 8117459193125526880288) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777027746147745798) (lf 1080959577006932014) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 66524279119913) (lf 1130525562327777302) (lf 66524279119913) (lf 66524279119913)) (node (lf 1567303803656044572) (lf 8117360107336654782484) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 140204310257855) (lf 8117540266714912718896) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88253503491431971867082756) (lf 16912449564) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 8117234002149041668108) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642313) (lf 7305739397988488773654) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 140750239694910) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598023) (lf 3211625) (lf 598023) (lf 598023)) (node (lf 130304812884109) (lf 138550545711156) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523139599) (lf 8191327223218675843084) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129856716849) (lf 8117540254620284813338) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7600842263877932630150) (lf 12482723845) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466531) (lf 9297996778346138517550) (lf 1466531) (lf 1466531)) (node (lf 135804653084887) (lf 1153040261392826382) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496543863466164280) (lf 1153043561135718432) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268893333) (lf 927853678659469317) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559987) (lf 90166597910564) (lf 105016045559987) (lf 105016045559987)) (node (lf 140202699579599) (lf 140750106034196) (lf 140202699579599) (lf 140202699579599)) (node (lf 1157564759124410608) (lf 8117423177522647384120) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 15503532199) (lf 1116994970222805020) (lf 15503532199) (lf 15503532199)) (node (lf 47834057990211) (lf 7231817308207136849932) (lf 47834057990211) (lf 47834057990211)) (node (lf 136905372803241) (lf 8191237156723686408214) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391797) (lf 8560262135479863541828) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1646725) (lf 3539315) (lf 1646725) (lf 1646725)) (node (lf 97318524510375) (lf 136353133035596) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071970524325265550) (lf 1153002877996924942) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1153054011731837160) (lf 8117360113933724549152) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11879456911) (lf 15435874309) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447573) (lf 9372026955618059157562) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061472918) (lf 6789095454835348815892) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024123) (lf 1153025969352065062) (lf 1024123) (lf 1024123))) (node (node (lf 10403070090) (lf 1135020364721520718) (lf 10403070090) (lf 10403070090)) (node (lf 1135011022429913260) (lf 104460249071678) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 140752388292768) (lf 8117540251321749930004) (lf 140752388292768) (lf 140752388292768)) (node (lf 3260685) (lf 8560280143281303289912) (lf 3260685) (lf 3260685))) (node (node (lf 7046897705) (lf 1144027563506122780) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 8191075021639542636556) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 1153049058022850582) (lf 1941707) (lf 1941707)) (node (lf 3522881) (lf 999920069864292432) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 8191345279398627213400) (lf 548869)) (node (lf 11879653541) (lf 1144031961552699420) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 8117306059743079727116) (lf 5973352521) (lf 5973352521)) (node (lf 2056395) (lf 7231844337501482516506) (lf 2056395) (lf 2056395))) (node (node (lf 1646745) (lf 3449251) (lf 1646745) (lf 1646745)) (node (lf 105015240155279) (lf 126457662455886) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434569) (lf 8191029986742780477454) (lf 62127843434569) (lf 62127843434569)) (node (lf 1153054011597586608) (lf 7305739403486046912544) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1204243) (lf 16643981317) (lf 1204243) (lf 1204243)) (node (lf 828761849185206420) (lf 1117004865827717196) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1549304248486510664) (lf 7969687075554907602964) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2089211) (lf 7231952435987167510576) (lf 2089211) (lf 2089211))) (node (node (lf 18143888236565) (lf 1117010363385823237) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341807) (lf 1130525566756962392) (lf 4228341807) (lf 4228341807)) (node (lf 15637979301) (lf 8560280123490093989908) (lf 15637979301) (lf 15637979301)) (node (lf 3260687) (lf 990896384243367998) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204363) (lf 3260753) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 113261241024556) (lf 11611234443) (lf 11611234443)) (node (lf 13893198019) (lf 7969822179145682452492) (lf 13893198019) (lf 13893198019)) (node (lf 1941677) (lf 8191147086930162090010) (lf 1941677) (lf 1941677))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 131956831289446) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134467) (lf 8560009904213916385294) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 7969849211738563002400) (lf 2056403) (lf 2056403))) (node (node (lf 1220629) (lf 1080958477495304236) (lf 1220629) (lf 1220629)) (node (lf 16577454231) (lf 1144052852273938522) (lf 16577454231) (lf 16577454231)) (node (lf 52232909840411) (lf 1153009475469443092) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902529118) (lf 7969849220534656024624) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1297054836503805968) (lf 11543085084) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 175926021586976) (lf 5534689831825006821388) (lf 175926021586976) (lf 175926021586976)) (node (lf 131407143297191) (lf 8117288050842128351254) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244315) (lf 999917877149286488) (lf 3244315) (lf 3244315)))) (node (node (node (lf 122887) (lf 3244381) (lf 122887) (lf 122887)) (node (lf 103915460059301) (lf 136351119769646) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793800333) (lf 7305793435686459179020) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734831) (lf 8117423161029972967450) (lf 17114734831) (lf 17114734831))) (node (node (lf 918828891648401540) (lf 136347495137285) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8855234388183685070992) (lf 9297942734051098345516) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 120960776175764) (lf 1044938477173276686) (lf 120960776175764) (lf 120960776175764)) (node (lf 16712130775) (lf 990879885126402080) (lf 16712130775) (lf 16712130775))) (node (node (lf 1253401) (lf 963869285229969460) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 137999044706330) (lf 12416622745) (lf 12416622745)) (node (lf 16980353229) (lf 828743700665794580) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099197104318) (lf 1153043562209460272) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12148056227) (lf 1135002771930857500) (lf 12148056227) (lf 12148056227)) (node (lf 1459205866317692932) (lf 6789077436038792790028) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15638257865) (lf 1153022669743390742) (lf 15638257865) (lf 15638257865)) (node (lf 3326247) (lf 1153042463637340222) (lf 3326247) (lf 3326247)))) (node (node (node (lf 335897) (lf 3285391) (lf 335897) (lf 335897)) (node (lf 8707709974640019669132) (lf 12482986042) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 1153049057351761932) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510992432) (lf 1153042461221421082) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731791) (lf 13825064965) (lf 2214731791) (lf 2214731791)) (node (lf 31339638464533) (lf 963865983809404974) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631495) (lf 5903633724897170210836) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303956299961) (lf 1153018272636338212) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12416393365) (lf 1035940073407561804) (lf 12416393365) (lf 12416393365)) (node (lf 105015911276699) (lf 1130525563401519142) (lf 105015911276699) (lf 105015911276699)) (node (lf 17248805081) (lf 1153025968144105492) (lf 17248805081) (lf 17248805081)) (node (lf 3547567) (lf 1153029269094957112) (lf 3547567) (lf 3547567))) (node (node (lf 8486285992611741450374) (lf 112156226453532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007486189767) (lf 8191048000041778364428) (lf 127007486189767) (lf 127007486189767)) (node (lf 893003) (lf 990874387568263190) (lf 893003) (lf 893003)) (node (lf 3359035) (lf 990900775847329862) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 1153043565162250332) (lf 155659)) (node (lf 15637815465) (lf 138546787336220) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 6789194529629104635916) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 8191075029336124031002) (lf 8389533805) (lf 8389533805))) (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (node (lf 105015105904783) (lf 139651802185806) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396716465226540220488) (lf 846761401870663694) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 958515) (lf 8191183119025716002848) (lf 958515) (lf 958515))) (node (node (lf 1812127763) (lf 16912523388) (lf 1812127763) (lf 1812127763)) (node (lf 12416606359) (lf 9150548944137946316878) (lf 12416606359) (lf 12416606359)) (node (lf 12691900403601495359512) (lf 1153006176934510612) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1711436586065756268) (lf 8191183127821809025072) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 51129237069845) (lf 126452763508826) (lf 51129237069845) (lf 51129237069845)) (node (lf 1432213954964701230) (lf 5460875833932270125068) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 15570862244) (lf 1153049057888632852) (lf 15570862244) (lf 15570862244)) (node (lf 3195157) (lf 972885284268736580) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3211609) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 131952938975276) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921869) (lf 855787292689154060) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 828746999200677914) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 139646903238663) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703085) (lf 136355548954736) (lf 7583703085) (lf 7583703085)) (node (lf 14564352149) (lf 1153012773601722382) (lf 14564352149) (lf 14564352149)) (node (lf 8389599349) (lf 7305793446681575456800) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182836931263069331460) (lf 1144008872278605868) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1107989974287270038) (lf 78071970005006) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 104576584816600607743361050) (lf 7010510426915794632724) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 115457101795695841518534718) (lf 882802289357127728) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3422871587) (lf 13690830876) (lf 3422871587) (lf 3422871587)) (node (lf 4765294659) (lf 6789068428839538032652) (lf 4765294659) (lf 4765294659)) (node (lf 1108013067185733798) (lf 8117306065240637866006) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3211553) (lf 140752253845596) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1171591) (lf 3277151) (lf 1171591) (lf 1171591)) (node (lf 97318390243469) (lf 112162266251316) (lf 97318390243469) (lf 97318390243469)) (node (lf 990904631520952460) (lf 8117459182130410602508) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911055) (lf 1153029267081691162) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370723237347941498886) (lf 11543830572) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 9150503889449974857772) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 1153029266276384782) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089207) (lf 8117540257918819696672) (lf 2089207) (lf 2089207))) (node (node (lf 5972893719) (lf 1135006071070359604) (lf 5972893719) (lf 5972893719)) (node (lf 1116994424494424216) (lf 1130500274231050272) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 69825364451407) (lf 8560117993903508357140) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304358969585) (lf 990895284463304760) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 6641602578041397330052) (lf 98962086723612) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 8191029985643268849676) (lf 1614019) (lf 1614019)) (node (lf 132506789404841) (lf 972880883672088598) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440941) (lf 8117459212916736180292) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1187975) (lf 3457393) (lf 1187975) (lf 1187975)) (node (lf 26941189349391) (lf 138550948364346) (lf 26941189349391) (lf 26941189349391)) (node (lf 113813078204559) (lf 6493920524759159963662) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419363561) (lf 8117306070738196004896) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3288473613) (lf 14362001413) (lf 3288473613) (lf 3288473613)) (node (lf 11363716797751741415444) (lf 9372026949020989390894) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 122609976533143) (lf 675621313334919188) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956185273) (lf 140750106165284) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14564139161) (lf 1117004865827602437) (lf 14564139161) (lf 14564139161)) (node (lf 9224218816401005428890) (lf 140754334122032) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832836769) (lf 8191246162823429537812) (lf 14832836769) (lf 14832836769)) (node (lf 3227913) (lf 972878680488017976) (lf 3227913) (lf 3227913))) (node (node (lf 3825541159) (lf 1144026463994478620) (lf 3825541159) (lf 3825541159)) (node (lf 8486430125394151096454) (lf 846764700271378444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909355) (lf 8117540252421261557782) (lf 909355) (lf 909355)) (node (lf 3506491) (lf 8191345269503022563398) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548883) (lf 3457357) (lf 548883) (lf 548883)) (node (lf 3959791659) (lf 1144046255204073500) (lf 3959791659) (lf 3959791659)) (node (lf 15638143177) (lf 7969786150348663422988) (lf 15638143177) (lf 15638143177)) (node (lf 8389500973) (lf 7010510430214329516058) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403029131) (lf 3473789) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 136353804124246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226405969936) (lf 1153006176531857422) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974899) (lf 891816091050360864) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 17046741118) (lf 12013707411) (lf 12013707411)) (node (lf 12416508055) (lf 9372062995410194464846) (lf 12416508055) (lf 12416508055)) (node (lf 14564384921) (lf 7010483405318030360596) (lf 14564384921) (lf 14564384921)) (node (lf 141304224653501) (lf 891816092124102704) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51129505521677) (lf 138547391594586) (lf 51129505521677) (lf 51129505521677)) (node (lf 17114325167) (lf 6493893502061884063756) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798918) (lf 8117261029244364079126) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162391) (lf 972886383780364358) (lf 3162391) (lf 3162391)))) (node (node (node (lf 172037) (lf 3342681) (lf 172037) (lf 172037)) (node (lf 26941055082509) (lf 98967723868206) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132727140365) (lf 990895281510514700) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584210991) (lf 1153022670011826202) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017453136398098436) (lf 1105948) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318524526737) (lf 139654620758136) (lf 97318524526737) (lf 97318524526737)) (node (lf 14832836805) (lf 8117360104038119899150) (lf 14832836805) (lf 14832836805)) (node (lf 8523817079) (lf 1153029267484344352) (lf 8523817079) (lf 8523817079))) (node (node (lf 810731505810817156) (lf 963865986695086126) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 81370504888340) (lf 1515577) (lf 1515577)) (node (lf 51133398229021) (lf 7010555462912068419604) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304358887647) (lf 1153030368069730352) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11476983971) (lf 15435874332) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 7305577262904345001996) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243881) (lf 8117360108436166410262) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178789) (lf 1153029269497610302) (lf 3178789) (lf 3178789)))) (node (node (node (lf 139271) (lf 3359079) (lf 139271) (lf 139271)) (node (lf 130304007577741) (lf 126455917625396) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062970472097415308) (lf 999876089399083020) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040714415) (lf 990876586591518746) (lf 16040714415) (lf 16040714415))) (node (node (lf 113811198697611) (lf 11678048302) (lf 113811198697611) (lf 113811198697611)) (node (lf 12148170915) (lf 9298239971626505338924) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 990869989521752078) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 8560280130087163756576) (lf 2039929) (lf 2039929))) (node (node (lf 3825475609) (lf 1116994971095728186) (lf 3825475609) (lf 3825475609)) (node (lf 11585104751532957843482) (lf 1130525562998865952) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14967038159) (lf 990895282047385620) (lf 14967038159) (lf 14967038159)) (node (lf 17249050873) (lf 7305766438277950718008) (lf 17249050873) (lf 17249050873))) (node (node (lf 10847144907794660253702) (lf 918836583665713180) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1630279) (lf 6493947545257412608012) (lf 1630279) (lf 1630279)) (node (lf 16712016073) (lf 140750106050582) (lf 16712016073) (lf 16712016073)) (node (lf 3457327) (lf 999906875724660804) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187973) (lf 3359091) (lf 1187973) (lf 1187973)) (node (lf 34637770711055) (lf 13690945612) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606491791) (lf 8117234003248553295886) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507057856689) (lf 846773497706709024) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5436219409) (lf 1089626) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995733) (lf 9150503897146556252218) (lf 103915996995733) (lf 103915996995733)) (node (lf 8191327264458147414166) (lf 1153003977911222292) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315186360) (lf 1153022670817132582) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 50031738724379) (lf 1144026464464650316) (lf 50031738724379) (lf 50031738724379)) (node (lf 139100906021037) (lf 138003474776156) (lf 139100906021037) (lf 139100906021037)) (node (lf 122060556402848) (lf 999880487445594132) (lf 122060556402848) (lf 122060556402848)) (node (lf 3178765) (lf 8191327247407931654200) (lf 3178765) (lf 3178765))) (node (node (lf 7046766629) (lf 1080977167783411740) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 720652911562194956) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 1153042460952985622) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3375425) (lf 990910671452045392) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 95669054717996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107553867) (lf 1153018271025725452) (lf 6107553867) (lf 6107553867)) (node (lf 16175177933) (lf 846773497304055834) (lf 16175177933) (lf 16175177933))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 16107044954) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107586579) (lf 7231844330904412749838) (lf 6107586579) (lf 6107586579)) (node (lf 111830139851395718072385586) (lf 999902482107449376) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161207443) (lf 918828887084204039) (lf 14161207443) (lf 14161207443)) (node (lf 12819259543) (lf 9372062999808240975958) (lf 12819259543) (lf 12819259543)) (node (lf 2040025) (lf 7969714097152671875092) (lf 2040025) (lf 2040025)) (node (lf 1153060609606910140) (lf 999902483181191216) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10478164982626875768844) (lf 1135039056419192944) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4228259873) (lf 639588118269378572) (lf 4228259873) (lf 4228259873)) (node (lf 131407277777063) (lf 846764700942467094) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293463) (lf 122058407919696) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1220741) (lf 3473755) (lf 1220741) (lf 1220741)) (node (lf 11068532859376786243596) (lf 117659421818926) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939109294114947084) (lf 7969849200743446724620) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735119) (lf 990895282450038810) (lf 8523735119) (lf 8523735119))) (node (node (lf 774698310208405636) (lf 112159112134684) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030833321) (lf 7895990184446622285868) (lf 132503030833321) (lf 132503030833321)) (node (lf 120960776290500) (lf 8117396132835138928654) (lf 120960776290500) (lf 120960776290500)) (node (lf 8523800663) (lf 8191246169420499304480) (lf 8523800663) (lf 8523800663))) (node (node (lf 1252047977019793414) (lf 1116988374025961518) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 8120639529) (lf 1130491477735243802) (lf 8120639529) (lf 8120639529)) (node (lf 1567320846287601692) (lf 8191147083631627206676) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 140203773386943) (lf 1153040263674527792) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10773132748219717271556) (lf 17046683676) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14161633475) (lf 8191020978444014092300) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642281) (lf 828744800177422358) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 8117540274411494113342) (lf 3162407) (lf 3162407)))) (node (node (node (lf 335877) (lf 3359083) (lf 335877) (lf 335877)) (node (lf 6936768500368374268044) (lf 139650057355316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232238784583) (lf 1153040261258608652) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129722695761) (lf 8191327230915257237530) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 927837190414786694) (lf 12482723847) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1466515) (lf 8855355985369596788782) (lf 1466515) (lf 1466515)) (node (lf 122610110881943) (lf 8191345238716696985614) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466033208) (lf 1153049058693939232) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805780631) (lf 927853682350473292) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559979) (lf 1130524463755657252) (lf 105016045559979) (lf 105016045559979)) (node (lf 139652943757518) (lf 855765298430066708) (lf 139652943757518) (lf 139652943757518)) (node (lf 3293443) (lf 8191210153817619808312) (lf 3293443) (lf 3293443))) (node (node (lf 11745419427) (lf 1135009369000722460) (lf 11745419427) (lf 11745419427)) (node (lf 56630687948871) (lf 7305604284502109274124) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150666052579047833768) (lf 1153029266813255702) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424565) (lf 8191345268403510935620) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253521) (lf 3252619) (lf 1253521) (lf 1253521)) (node (lf 105015240155307) (lf 138552156323916) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071978770998050958) (lf 5682272792713718054926) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9445818464107210014896) (lf 8191147090228696973344) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10805715085) (lf 15435874311) (lf 10805715085) (lf 10805715085)) (node (lf 101716973625493) (lf 927853679464792140) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 846761402273316884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 140748629082150) (lf 1040507) (lf 1040507))) (node (node (lf 12483518610) (lf 1144027563506122757) (lf 12483518610) (lf 12483518610)) (node (lf 138551150198964) (lf 1130524465500487742) (lf 138551150198964) (lf 138551150198964)) (node (lf 140752254075040) (lf 8191327227616722354196) (lf 140752254075040) (lf 140752254075040)) (node (lf 3326221) (lf 1153042463234687032) (lf 3326221) (lf 3326221))) (node (node (lf 11342766245) (lf 117653784674332) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 8560009903114404757516) (lf 7047028807) (lf 7047028807)) (node (lf 1941675) (lf 6493974574551758274586) (lf 1941675) (lf 1941675)) (node (lf 3547567) (lf 1044956066809086032) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p34953 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e3e446878ea2f345bc3b650a1821204f23bcd0a10ef12b761c58adca2ef0144029833490f7221c43d869e8fbb224c3ee483190fe20c28bac7ad1637222c3c047b190fe1ec2588d17516222c6a8bac54d0aa22c528b9c6bd0c7211fc23e854907ae1cbc8728596a2e3208c8b7c88d0ef145b60b6916b8206022a1bec37d16f545a628f86f8a2cf1ee43b651658d4e1302854c06d215220ca8b1c2fd06fd458603684970ee31dc43b7515990621dc643f88248cff01b43b88867106614421bec6010e1217448ac867f0b1a09341be515fa0420e8a8aec16f0115060628a84f882ff0604013817e9623153c588515b84a60e028acc6a10ba21bdc17d858ca2af0ae48aac64b053545361ab914d0a61454e19a832d023605840a25151877a0ed425f514f8c2e1c4a8a6c7f10ffe210a8a5c7070d9619343a150b78e0a42da415c8871055416638181770a6e41628a4c7ff0fe144ae2fd85f92255216e438885a913b22743f387298dfe1ca434b8352a28f414c44751458cce0a8414b50bd8b0242f28a1c6bd0c721c9a8a0c1e5053144fe07e80daa27b0f7c2cb50e3a0b6438a680c18b032a340289dd015227308341a7513789de0cd289ac2a5074d44ce210844ca263105404547a391161e8a897d0a900d944b610585de8fc721443f151158a264452895c6cf0e811d1e38483950e8d44a630f867ca24f18cc41c51258ed21c9a891c6330e4d218e43185f6a243191c3a0511f8d9a1d0288ec3df1fe5224637e86bf0e551d8e3b18890a173121433447698a721c0444e88a10ed21d8c447883b2172179c389511b83160e9a868c701083a185486851198456182a88bc3d5089920e6380905b1072438a88ac4a109f1444e35584c0a0bf1c2411583950caa0da43528748907320e439387690d12417a888c89f1071438e380852d0a5617b4871472d8dfe1cb2887c3eb2035443644888930ff1416e37e889d11421da43b1888f1076416a81ac709206940a61c590288593128c2528032858b0b2404082c4a2171c241c99016a2131c241c98748a20f144c27b51058c420e0a27ec6d5066913de27e86a309ed440e324860aa20310a421380328e1b1bfc38690ffa18a43f637f86bd0c721ca22cdc5810b3543ee32783eb0da216c287cc42121a543de1cb8742a1eb08140ff858c90bf1da442f85f690831c542fb888f113e217a3b2c765108143ce30a853521e3153c37f90ef0e1a223c3b48839113a4122877c54f083e18fc37f86890d1a1c9c8288528a1db224c41d50eb884a108c0195051a0a220ea874c02f02f90efe05283bf024600ca873c2af0ccd439686088a2a1c71a5439350e18d7e154439350df912e205e4388816a1bb184c242841b015e10fa86dc66721b32244449886aa1af407c43450d5894213ea869c62d211143464508763107622743b4888f0a6a1c343468528a19f18cc866c6ff0e51432e311858ca19308ac14d50c78c4e4222862d0ad1139430e3b4888f0e1d43064438858a17f0854153827890c321842fb50bd87be166a85dc101059542e638085390a521a3438847278dfe1c9a85bc5430e3942d644e889f102942ce0b7834ea16308641558278a15f20e4856c89f111d1f5e43887d6a157038406f802700fe0512854c8670ee1429e16f86ad023e0cba852c3b507dd02fe01e8253017d428e3c790a1911a1eba84fc119022e1ab284ec2d506d1426e36a8144a1330b4c1975097807e0b4c16f8136a0371b4c80d4ebb8ad61a0a75cceb91d760fec7624ed1a12e3b442048ec4a12f102c2038eca9d730ff42038eb8a12b169c305509380aa0eec21083eca123014c110822303cd3abe75783fb07f23ac2757ceb908023aba847c46d07760fb2845d08b211a0fc41da844ca11b1034226508b88da4062844c709044a182a843c64f210b1084305507b844241ea000c01300020f12841c0530406022a840c115026d41fe08a8167026d139e27684e70d5941f60b581a8a0f7194414c507980aa104404550779dbe198c766507584a60b32839cedb0e763b7a838c12302f941be38386cb0d5941b612c9064a0d7045417f8136a0d34194060862d04c1419e07f81a8a0cb00f405f47b9911a1ee2831c0ff184941860098009000201b41f0876b1017222c405505d8dfa4174296835510721a3c3b4905f911e1c5282ec6fd0fce1fbc3b48765111e210482dc52b0a5a1a342f38714a0b30d6434e852ea0af1c14311871ea0ab178c38a8877911e1da43f3887706a617cc34f45e38bc617a434f835310f6221c3f55053913e1f9a828c7631141413e16a8308a09b1e6c43f8784a0971b5435650498dfe18fc20f87270d2a14a23fec21706ad1d9e3b387fca08f0b6c35650458e2617a41a95043839a41061ea8590a07f1acc30b870ea07b1c2416d8368a0771bfc395872d0d121784387503186aa1a3c818503991421fa644987e8a06f0b441a9503585b608ac1b4503386760e92818c3570bd21c3a817c4150bbd40b637f883910761da43b1888f11421c342f08726a0571e044458820a0531bfc39588a10ec620ec20e861920521a6429450298dfe190410a87290bee2284430c89310c1409e35786150e1d4096358833b0dbd408e152864107160e8c39490218fee407e44f889ca03b02bc0ce501b8ca207942d8501987760fd280bc6cf0e91405603f80850599) (ReplayFast.packedGroup 6 0x15041ea84a10a2612fa90cc421222f18942a09116a42f189488b52158c521c72909c09d01b548462108478a41f19543618740a41b195488f520b8c2a1c52904c62507aa162a903d0af0e21481631190b6a4071abc900c6150a6a469c8fad0af0e29477e8a38356a3ab194c88f51cf8c52151c38e51a7893614d48c2c41d0a5145ce329916b8ab61d02420c6fd043221028a9c41f0a51453e20e852ca29b08641ad513d841e177a87bc6c3217f194c3a0481d903a42b641584d6a15703f406f447b8c0611ea850c3b507e1422e37f9172a0eb1c0c8a650558dfa4152822c6fd20892bb60278aeca0d70b7c8ea5059883a4162834d17722a5179601e90688bc717942f150318dfa40c2811c6ff20454126360913ca06f0154845489f8a9e4122449c58123e9223635191ce91171c1c87b4887832a477a442c709234d21fe381903690fb012485048718b024612437c20d22d5219e37f90ac8ffb1c0c3fe48658dfa453a431c637217d215e02890aa90ab059c8354853812e41c2428c10120e90d5e3818356825300dc09445978b02165a0dfc039037d06f601c81bc878b00ec1e243c780760f1a05ac035016902c601a80b0816700d405940b7806a02da09ec049027904fe024813e8277012409d412d806e04b2065c0470195033e02380ce81a3011c06841d5809607520e9c04b03a504be01b812e879300ec1e441c1807207020ebc04b03ad04ae01b812a87c301341f043e3809a0f8a395c6ff0e5516662c085988f9b224c3e64827913e215a403c867100d1f0e43387c28f77219c3dd477d90ce1df23c3c8670f0d20464338826901f219c408480590fe20123e0c87f0f811e6e43f879a8f2321fc3c847ff90fe203a3f0c7ff0fc11f563ff87d49033215440c47ab90aa1eaa426c87110c5212e438886e906f221c44247df910e1f7a3fac7f510a520a63fa884a90131fd440448138fea20da401c7f510511fce3fa88128fb721443f947c990a21f6a3e2c8510f891ef642887bc8f7f223440147a5911a1e9210fc88b043d1dd6445884c8ee7222c3df469f90fa1a7a2fbc8650bed087e3e4821e80db1dd4036476d8ee601b23b5c76d00d91d863b5806c80331d8400c475f8ebe006241dc893107614c21a9c70306a50d6e381835a86ab1c0c1aa43598e060d6238ac6fd0e291c4e37e8712a04f1bf4813472f8dfe1cba296c7010a5914c638085308a531c04294452b8e0214aa297c7010a5d47ce02791f2a3d318848f451cd8e0e47328d0c707234144fe027913ea3ff187c8de437d8e0a0df28abc22122ad448638391208e8f19543a3511f8e0e447a84dc051213502fe08080bea14b015485250e18c7e438284ec7092139423e02a908ea0ff00fc83f5081807e42020f3c05303cd0fc602a83f087eb01541fa43ef80aa0fba1f6c05507d90fce02a83f2a033015480c47458e0e1d123a1c7070e851d0638387408e931c1c3a450178e0e405a1b8c70906e11c863828720818b00f406240c1807a030209bc03f026d037602780dc81c3013c070414580a2051206fc04f01bd036602780d881b7013c06d40c3807a030a063c03d018d073e02081ce86d31c241b4436b8e120daa1b6c70906d90dbe384836ea07f1bf481f47238e0a1c8a38fc7050e3d1c76382871c964f1bf4593518d8c3646328d8c62123612bb606c809f15af02843054ac795ae0aac1578ac695af2bb41528ad6a3fb0fc41de86aca3f71ab48fcc4a7095200ca8fbcea31ea60e8479151f58c7216628f9c0a101b547c61158391053547be0278053053147b60f291c2a3d7174437a4b278e021bfc59351e5a3ca015427b51e9858246f277ecccd04e63bf28f3c6c70a2a1be28f2c6c709ee13e41de83eea3c7128426151e19882358c0c98ea8a3bf061c0c98be4a3bb058c0b086f8a3b712c435651d98c92475e210847ea3ab45dc016811b03ce0cd28e9d1d3032a065c5df51d39b0a064c6304bf197e2345c0cc8ea89adf35dc63c84611add46ce011802502f91fc63f887ff23651f9e37e87e6a3a314cc8e5489d8dfa22728e5c03f0086472a8e7c4db0df11c3e37e870ea39b1b0c8d047d190e21f428e5c51f098d47266ff8d11031a2faa8e3c6490901471681083a48e231bf43885037843240da8e1c5cb0d8a467a121c2430c154706021918ca37f349c600818d1c2546f63248682a15b126c2a6852a913b1c3c856889c903f21c440f51bb8a9a1c9a861d0c317de063470150c3830e064c5ed47e7a1861f9a8dcc89b0ece0e8a8dbc6450cf943fe37e90ff0e1d46d616882e8a36722a487e51b1807a010415c822104c546661529198a35f181434151ad8e0608641a9827b0fae1fb28d5c03f008246a61698349060d45e68bc806ca34f0a041438370a34b192c1158391053d468e03b807b058546863238742a33f19142d6519da0a61fda8cdc6490cf9466610a8278a32f1b1c8cac5190de9464e28f86f4a323147c36486f490b32164443881ca31f0b6c196518d8ba2162a8c5c51509e91e0628f84c2819b011c4458781019946263838709050e0e628c3c0470199461631c85968edf21fc3b7806c8f6b20a40d387f50f691dc624a877100d9459e03691670379460e0b0808aa30345b48b586f8a2ff20b43cbc88b0f2d45f642d883ea2d705ac8b54879912621e434f47b1834e1ec43cd517b905e)) (q (ReplayFast.packedGroup 6 0x4f9691e8596a7c743342f78352a7c31b749efc83710d94f76157823aa7b70cec8da50e78c26439a9ecc61d216d46de2e191b6a7af1b3c89053d58c8e447a9e9d30521994f462ad926290f30cec168887911061b729e7c4bf098e1a8c252922b0df14f363ac91cea79718cc1c49338a793171437d53c787be43842a888a5103e119a9e2c76511321c4a8ced19d07454f0e38386cf26ad21ce40c8872a7830abc1d153bf842e0d4a9dec5b30542199a9ddc3d523194ee62d99208a76f1b4c35653b58e9a42da936c6ab273649b41b750438c5a410a9d9c301098d4ec63078712a6474c8c45153afa03e43329d6c6a30df54266364834921314eae80f8726a7530f5426252a18c4e4a829d3c191268d4bc61f883ed21264bc2375c6f30dd60c5c2d653a5823e047435653a3812a03e483280c1267603643f9c4210cae4dda00bc017001e11848c383e10fe61e2a9d0c15d2136425c356539f8ca20a5a9cec0fb0351115e084812c889f115c2fe844e888b112c222860a8f6b03d43da8490a7370b84117836ea7330fe41d7812b26ea0f129cbc6270b191f1e3f987c6a72b00d40788760a727168427083f0a72317fc3048452a71f064c095538d8dde0d3a9c5c10b030e04aa842c4110b4a189484283eea71301ac033846107c204fc3f987a089030ebc1e2447b88f612026f2c04d009237929c3c64d0e914e161e2877f90121dfa970c08525c1005609d801503a54e0e44582c4a7031b3c3a2537f88220fca9bec65323ad4dee35184c0a6f317e43018452a6ef18b495b537590121e529b9c7f707494dc633190128ee71dcc0e9536f8de6177a066c09301994cc63079330a6db183c9b5c6b30e1d4cb6169932ca6d31b4c32881e50b594d9e2fe860904c14d963158722866707d401c8049029a44ba195c3330d4a0caa9b1c1550212134c09e5361895a1ab2090c121012e0d8c0c1535f82421ab29aec64f0da616b29adc10902554d6609592f310f94d5e16986ac85f30be409b535586360c3c356535386421ab29a8d2e302554d3e085818d0255213e3c3884ea69b025c060534b814605f23dbc7730f6d07563c6877303a94d263cb813ca68f023c8c380b3268b45bc3c153438c4e182c124858ca68304a4979813ca67f0b7c01940cf811e033a247c48f0f091e9e0878179027a1e6c3d3533d82f21e8c3bb533b812a03e406d4729a03e414c39453398e064cdc42687ed114a1ca299bc6930d364cd68669333a0720d4a998d0db0e294cbe88092f0a65b1b24196532b82964c4c08787850f3604f2898c04322614ca6897806d0f3a1fcc09e801707c14c9e20380f50ee14c9604a9064a64720dc36e53218a9a49ca98fc2c909854c762f090cca6371a5c1a95319821e04ea98bc0e901ce39e298ac16705fa0d3a989c093230d124e07a80eb1931123e3cd813a83af07b40eb4065891e019424953118da616c2987c0fd050e4624576530da3f213e2985c6bd21fa439443853098d5613e2983c21904f5428620690a0a60b20dc4515303835606f2980c28701fa0b0a97fc70905b6412a97ed0c50e25067e057819ea5bf0b6c96f52fba18a1c4297cc0ff018d4bde07d80dea5eb04a4979c78f0f314bc6327860aa5df025c0be52ed813a05f2975c0f9018d4ba63ef82eaa5cf0b6c19752e58d5e1c42964c2db07264b2496552e38efa1e4a970c07f05954b7e1c892dd84560dc296dc41d08814b5689792d4a5b345fc28647a9a2221ea296bc6b70e554b56419850ca5a7079419a517181e2125c8b880b4a5a3185438952cf82360512835d06b03ce00a40be52cd86924b02965c6cf07261d0a964c60506e14b1e0dd82eea5771b2495d52ab8d6e4aaa962c64f0da20fac2d552c38c821cb2960c2d30609222e367865511154afe35c887aa57b0b740f352bb86921be295cc22105354ade110860aa53f185494f52b58d86464a959c655072a1d22958c3d709f50ea615483a8a55f0d8c35652ada202182a955c715218a1caa954c42124cf193c93352a78d861d12952c6b30e294a8e1e18440a3eb18548fa502d8d6640b487152a1839a163294fc61715994a7616a836aa53716cc2d64b01883e107458052998d661c4294bc76f0f094a5685791a6a527182413252918b661632947c4a109814a361e584bea5170b54182528986c205fa943d0c511214a1612d860a833b10d40ce52838f1e1daa940c1cd24ff189c2c8527d86ea1c8a93dc6570c1549e641b87eaa4ef0b5435652758eca229c39552738d6e1abc92f5271844a4272937c22f24db08c4164526b81324192934c16b0115499e1f58478a4cb171490452638d9619343a052618c2e1c3a92fd02d0a52179c2f68715218a1c9a92ec5e10e4d496e80f85290bda1c9a92cc5b307ae16aa92bc5010db54956862870e836b06d40e75253876a0fb2928c70f228e0d52927c64d0d96103c20b85aaa49b128425f524b9d9a3b0c2308ca8a493427c1798136a48f046c84d5245a1da14a2921c3c5101201b2920c6230e3948fe82486db247b209c440523b9da63b0c2698daca473027406c52378ec6220a420c41b108148d62a08574a46708442ef5231906e20f2917c543098148b632a8297053a08b406d522b82ce04da914c22b06d1489e8fa852ca44b0b441aa5223813a0382910d09f026d487e2a0857ea43b04f43cb8760a437) (q (ReplayFast.packedGroup 6 0xfc2a77c2df16d2129435654ed831a304407f94eb888e0302a74d4e51821539e5b494e71e060c6c9d254e796d207bc77983292749539621694e381fe0302a70c0db1965537e18d8304a9bb10b421a94db81823042427c0eb08c614948c3884f0aa5536607884350165535e2b58f22a97b024405954af82a252f22aec6cd0aba52123ffc82510461ffc8b794af28c70fec1f047b182961ec409e54518292518ca2854d5811e03948c354d3a74a0512a68c31f064e1ab28e6c74f2399533e20783ec8f671ecc78f85671e4553369d18cb2a97b0424a2f47b3a97a52d473b851f0a261ecc78e856d097212dc2a08d351e323c5407a94cd1822533c6da948d1c3e061c085945ca99f39dc084945d030e387c9a68109299e04b4172943f23ed533e3c6879728a1532e04a94caa99b100421a819313ce1ed42a589e4a99703e406054c9822605123d9d4b51cee1ecca63c0f51e31531618a830d0d591ecea6294b51cee52f43d981a6a98b52d4a628e768f6752d473b87b3298b065c0c581951822387c69a94c3822a4bba3d9c7b31e31530610590788f671ebc3c78513296a39dca5e851d0a421ecc78a84bb1a6a04ac0838109028a36d23d9c7b310221ebc3df840108661ed41e294ab08b20eb41f68f16a96345bc3df94b0a97f12444128821100a2c6c1e28013230d52f6a5a8e7716d205440ab814b1a6a3c0c6da94bb895e4d52a5cc525032226d2a5bc91b122e022aa5ac5731e4552ce108834ea96310e40cb83c5295f004c05954ad803a009404554ab87f6117c24854a9887202caa53c00f0165529602683af2485528e32785aca71705449c554a18246060aa4fc2fd20fd527604c809b0c15526e26f948ca933118c8c3542783fe509aa4bc461230d525613980caa89f00dca275493806e0554203944ea9230954162548f811e10d405a52d98c424b62a46c163259d522e4d889b50a9e26faa44c0f920c9521e01e80ff011520361fc83af07c20f143df880ca90b194c3a45483870e21faa40c6af0e1d51fe1c482170e5147562ae91d486f30de49b2547d8c36466aa3dc46f08ea182a140c2810516182aa3cc10b031e4e62240c3f701062004240842d018108fe04280870b4a177a11cc2390bd208fa3dcc16309be05120dec1ab00961dac3b687b90f8a06f415281d2a8ef052c08787b1027551d60aa9473825645ec284547189d2047c0a2546f88e60fb2a36c1e7005203620dfc1eb035606faa35c21104121632a34c4732425519e2508515098551960a48109031e4d62a31d2f302555186407912f000e0f82a2fc19528bb069c851812aa8b710342399252a8b300ec201912ea8af024c0654c2f98420e74617545584c2099c08080c0a657039c995434383ea0d0aa29c14928a3042409d544fa25e1e4c095544d81f2025406c544b808200f413351678356459aa24c0fd050e0b2aa23c31125715116011806f0181510e89787b3034d51063ce813ca87f020403f834ea87b021c044834ea877053c286543982be06a2a1bc165035145fe09e917f0a1150d6072912ea8670624a19405d82ba0172a19c0ed012202c43bcc779034d50c601380c0a85f052c09e542d900e1e72a15c027026d4d4e24d852aa5b30b04341480980da20241e450a991421fa41aa4b338412098a4d2c3110ded25060f383308fcb18cc35b90cc8dd74b6409e405980920164644450da1521422190c80f10650166026804b19aa32bc3f285a50b4e16a402c86f50dd61bda02ccb33009632bc0268cd50fca16a42d280591282337419081dd26c214324a0c04b195e0c5c66087e5064633348a589408fcb01640258caf009a33540288b3306520c84275804d19aa42840258caf166647f404484110a1b163ca1384f38c4e162a02ec113026d01660258caf009a33545999353009632bc0268cd51666016402e816102c650ac6608cdd0b4a1b64672405d809632bc599832306520c5c853814480b301643f2804b195e013466a805116660c8c1948321199a47f40f2914b09e501663f282e5009632bc0268cd50016016459986d7134a31f40968795102650b40268cd500b2017426484e30a1a33724d2d42d09d60bcc8f347e5809632bc4d2804d19aa1044672840f19ba0b9402c805d00b61b641a187e510261442a16c05106520c8418b86f70b4a47f24d2c317198125060258caf009a33542d281e519ca1b64279c9a507162502275c4eb09e61ab29a9c4eb09e64d4aa15c08707e20ef41949352a85316942d486f4a84f06c40e7542582024192a11c2771de50da6170822f06d150862c8820b0b15507e0b49080a83b1b9c356523981f648e2a0dc49b0a615066108938d82d64e329d5d3ab1101505e368941589421ab2343c6c9065d1a1634385f90d0941262c09048a827191c965541182be0512a07d0af0a5d503638a90af22a5502e93090d921cd502638a9407a46e1b6a884c6530ab644228b5c6530ea245aaa02c6cf208d500e2cb86db07ae140427a4ea59cf23a941cd8e88a47f18d42c085b5247d500691b86dea7ff194c80b53fd904e223a9fdc897109619921f5c3eb0da213d28ddc6bf23754fe63649046a7ef189c13253f5a4aa1c9a9f9c7630e1d4fc631485470e454fbe25092fea08f1c2482353eda29222a486653eb8c8e1d4c96553e9840e0b0a9f3c6d5065d1f6615a916f0fb1) (ReplayFast.packedGroup 6 0x19c790840b04d200dc0318808a6c7012401b8b690a1e1432848cb690a1f03c484844819b6a01240338f2106323c6c20582691a6a009c012801d005a120426493631cee143c36a930ca6c700dc03194c70a19143e24084c91b6a143c400c5651e39143e0338f2106323c6c20582691a6a041c01281991822521c0b58f030db21baa240cdb5090200bc02480671e420c6478d840b04d234d401b8063004a00743ce87a1225e204c071808b10023c7c2688f19081603d473b850f02d61b647814801a8de3c640758cb2890336d41348800863309a40338f211a6a00dc0318107090239dc18c8f17081e3c6407a840926c64e649c28db4a6c7019c7908f19081212041349362a71b018c083938580924e229b1ce7701ea34d401b8063116a510a18cc3191e31179637293a48633120473b85e502c60c646da45e59a6a00dc02680671e420ffc0318269090239dc07a876b0f7e009c2f294ad08263c541d794dd07890c66026806300ce3c841ff82691a6a00dc18c45e581061792830c187034d1796026806300ce3c841ff82691a6a120473b80f5020e17946da9399289d1796026806300ce3c841ff82691a6a00dc2408e77063303d418c4481890215a478f44818bca3c5c2408db50092019c7908f19081205b41348d35006e018c5b484d508be41842098f15075e0f8440593038ec24e54848c0eb299a3042830c45f09aa01240318025003a521c0458c1101c603ec9ca906119662c6ca4b45e5890236d402480671e423c64204816d04d2018c012801d081e521c0458c1101c603ec9ca8cb31636023c2b494991e3d12060b680250236387c2408f17081e521c608856f0ad23c74a5c8f1e8903019c7908f19081205b41348d3500c6041c012801d009a120478a84132732022c071944e8903013408d8e1f081200dc03184811822063404880f122f25362240c11b1c3e009ca7294790ade3c72134d4ff1a6902b621a938529b1019e69a80250902019c0a881551cee02b478d40678b46019c69a810702561e4c4038269085a424478a8403079109a669a806704d21204a188063020e1792848c10702561e54409826900c6009478c9493080e03ac07180f5196614248988e770992057c6da84d109a63c7ca2d8f168bcb038c2f244819822120403381071a6a09a403185a30bcb524c78c4269809253f46da40ad882e53da033cd3500ce4e646da80ad1cee1ecc78d94c704d20524024803700c60c660839388815b34d403393991b6a0c6477185e51822066478e80ad295a42442b78f1aa1233c640718149009200dc0318107080e44bc3c9812d05ca0b9c781938d1e4502b669a831900ce4e646da85e5182205240248ee3006e018c083816d02d63c6c78182e7025a1e4c3dd81c100c602b48978269880e3c6212fc25f0bfe09a22f2c1491dc6018c0838027004a521c07f906502da05ac2f282351e363c0c173812d0f1a1e4c3cb87bb26063bcc84885a526c63c5a9ccc0250236387c0c3818d1cee30440af948680cf020c1fb8411082e105478b8f191e363c540aa8067273236d2033c4171e36105478a84111e2e0ebc78c83f70106009c26980671016518ca52c45908c253829ccc03700c6009c5b4811b1c3e063460893a3018232cc21694a4863334d401b8063004e00945b483191b6a046c70f94e729f639dc0af94ff273206340c78c111e3a521c07f93a3018253b42088cb3085a3c6478a8f17294b03aca5253999a6a0c646da94ff29fa53ec73b815f29ce018c0838027003a161ca278f1501c641e478b8f19273203c421694daa9ff05542d154fd805e01340258f171de6050c20885a507e153ee78c83191b6a046c70f8d3501ea061c0a894f5820e5172a73c58729ce3c5218cc5871e2a0c64a73c4011e3150b63d781a69003041c09d431986323c5c2c38f151a6a00b4a1681cf29ce16142088149009200dc0318107004e00bc5b494f5079220043df87970ed653ec12480c125e2132409e54fb89023042a7ac027085a0304a7d54e78292012401b8063020e038c9c4d3890ec150b669a83191e2e161c78a8149009200dc0318027003a0b9416c81cd08ae0c143c98807225e0f24071842d20f2030c0b58c1101da39da9c4c79702754c7e0138025003a00b498f448181e23c6218cc48107f20c62240cd350902168e3d98f1a890350b418cc5871e29019e0a4804900c6009c20a8f191e2a4e542408c1080c7539c6da83191e0607f4790806308223c5c20b8f1b09a6105478a83af1e32020c0358067020e009c09e879d2712203c65983e108b2036a031c3191e0607f479081f51dc607bc77994e71b6a01ac033806303d2041c0178b6929ea045408c909f1c3e168ca77826b0daa0fc42c38f171e2a0ebc09d87990f3a1efc3c383c528ae10b465994cb29f7304421a8f18a85b0ebc9b1942d078d53e60c39476a9ef05b4a4354f5804a0074016802705920c6478181fd1e4207d477185870f66130aa77c02d03ce4ede16f93b68b3f167c0f3864b0bbd47ee0b794b286332da4a778ee303d63bcc18c82df004e00b400e8025005e07dc79094f50b4a47eca7854f58f663c5ca738db500d6019c0838f1b09a645faa79c18d297953bea738db500ce041c01794ef0da60c6436a8ef303e23c843d98f1b29e23c5c269813d0f321efc03585871e2a0ebc1e354f18822)))) (q (q (ReplayFast.packedGroup 6 0x51ce30794728f63043c3d8484f8126213a3ffc6b70ffd4f1e07694b0a0c3052c83053a781ca4e9a00bc0eb002d4e8608993a0a66f18fc9e345eb8bd64cdaa80c14f2a010fde07583f68b3f08142cf548f81d6523a9c7c151271d4d1e0729346a6df08449b752b58ea24ad2283c1010a0d3c861ba8f20a63f04cc98f54c982ba5322996c3492659412631d9048a36f186c8db40cf81ca033a98bc0eb262d124e07b8492a53f183c94f48938d7a224a43ec14910f921c635e887090ab00fc42a4851841a2142a7fc0f929fd543e3ab91cea7b31d649ec5489812a522202cc04700b14e1e3659386a4a71034929437d8bf60df2852c40d21495436155919ca3730aac8dc936caa170e4c81e42d785b20b5a9edc6b127b546761c3919d2905531e36194c6aa13414c1a955078d9e4c0a9f6c38902ee4fb41ab515d8bc217a499a5137a036079489b450b841a4572283c207049e0b32034c50700d2142aa82c40701ee1d8242ec7bf10b91dfe078843507921dfc05b5503896a1ab2a80c4d3021e04f2a7fc0952676195c06c4321899e53fc1908508a9ff133c22f83e0a9fb1b442d75329809a134c994946100065102a7dc08901060b2aa7bc049029e1dba56bc64905950a4e116829315ad53d6324868129db17f423f54eb8a3213daa74c10b02aa063c09554e788c61242a72c6210d01003601d88050ede00341e254e18202202aa4cc0e5011e118ca4c902b092153763c9812ca9b70294051860aa9af029421542d785ae00caa66c6490842187c305443b8c2a107429a843aa98f1d3c89052778e1249daa5cc2d705b24402a5ac61f08424764a56c281295703f457654a5883610eaa4bc2af24c251e686c8668a8e70aac33354518d461be2a18ca9b151e152c552448fa626043c247429d96361e5c8c3800f02750a5614e8605052909ee31b827a8d231a4c34885f6a7331604318885ea72717149b453898ab2156c541535b8c461c8a790d09d1e3717fc39147b38f66113278ac6d509f53bce07d9212988703fc405c09720c9200662181991ac91ffe35793f48f6718b4832844e8b4719142d543d182125142134c14926b50756277814480cf52ac22f87fe80c7168c1e8880b1b6a1ecc0338f17099e3c7c134804d022634d4083806303aa513ca6394d71ced07564058db5022634d408d8e1f030e063c4008e7680cf1ecc01781d500ce022426483f103ba019c044802f0f6613241f886d326b10756017880b1b6a019c04487b309920fc42c98269022634d40318107040a082c1088ef31dc63c0c0d582e703aa04b23d9cf211e2a4e243d98f1b07a209a44058db5022634d40839472a71b186c2c65389901636d40898d350236387c0338081004e063c0c68f1d29d63042790c7b3101636d408983c3023e130a1e8c02f101636d408f811d07a23c62134c80b1b6a044c134480b9e42202a9afc2df0249202e40585a2a6b30fb4a5183f0a607048c9af480b90160124031810709a6134478b8f1f28623c6420393031c3e045469a803727114d2621b81992123023c84853039016134478f84d31e2e00bc033808909920fb4a378cb308b250c4083848f262541063129040a1230394059480b9e32202c790c14f0b45202e0248063020e00bc7908d35022e04641e89091027a1e743d0880b10263c5425d85091e353c8601b804900ce018c083934921224c0c897879908121e3c790820b04223c0c77182e702594d263ce9303820e04f25b4c1ab03a5202e01d8401225d1de622c83ec8a1f1164989406780ce3c6218cc7790165019e287803b1e2a0c6473b8067022a387c25e8f1d031622c2287c02f00ce045c08c83d1063239dc07a81131b6a052c9c64481881e022a1fbc093292d0f461fb840907f63c8478b8b69080e120478d431980ce046408b8025005e2da40b28f19063252b4a438c1107a2102420383fb1e423c6c78b8481a7261ab21e8c1151c3e044c6da80fb1966024401a80e30092018c2408f1708c2525c1e887851e3a1dbc0a784b91e35120608a8e1f022636d401a804900c6041c01784811e36053c3b08b1b0f2e4c4c09e845909920fb2240c1151c3e15a478f846307a212e478e43d1886e4e9a18cc319296a3c6a18cc3f700ce044c6da804900c6041c0a783191e2e103478a803b07a2134478f943127110f460898db5029e041c8bf431980ce3c642408f15022636d4269814f07ee020c0248063004e0c649ca8c1107a20302240c1131b6a134c1fb8083004e0ebc240880b294a0f82240c03b022636d40a7804900c62da4981431980ce044c6da81072691019e78c93590a1e120408d8e1f00ce3c8418c8f1b081609a469a803700c6009c5b49479273206340c7808318223c74a7193a329d610b46598f15008e2022a3cc48126b2057c28780671e420c6478d840b04d234d40318107004e009400e944f025601340238009001a1e4c78b8cb30efa201c07d808b081a3c54a6c94e907894d66287848104d234d473b811b1c3e061ca7a450f96d2143c78c448180ce3c8418c8f1b081609a469a8063020e36d40248481289e4d6426884d31e3e3c5ca18cf1901e203ac6088cb3270b11cc99d5363885a1242240cdb506323c6c2408f1709a63c640338f2106323c6c1348d350816018c9b144819b6a009c2408083081a3c6478a94dd21220c6478d8d350092) (ReplayFast.packedGroup 6 0x5544aac533f85ba4cfab2ccfa91f6a1b647a95657a3c21a0ab2ac6cd0d59594ea3f87caaca30cec35b9022ac9f2c7c7ad564d85ea1ab2b25c6b72c8959260c38d54ac8f010401f8308ac8b0e2cb2056439cce061c6c445eb8dfe17aab20c641219958fe369919e8fd718cc30792548d3f1facb1f45eb8bd61a7c43d91492c7f228c9f145eb8be617aa97dc64107164bec86651198c964462b1ec08f01ca02d2a8cc64b2a31129e27c84f7094e0fbab1dc2010585571e2c0841f2b8d52d6a5a91feabab13e427b86a70952129c02a95d4ac731c1c32a9118ac6f3b646c4819318c546e619d91b8ac1358241b856358b861a02aead5d50c1558ce30f95a4ac631084228562f9f7e0e7c79e562da4a6162a97ac10902924bd2b15c64d0b554ade31592b6ac530aacab955418c6216d435c9540ac4f188c2c8562585565892a86c33b2a19589631b8668ac47010c0208590ac431b3427a561f8a9256a274acbef1d3210d474a561d870e292ab0dc1b104c556fe30b9261054a0854adf889680331fd400c56198b0218ec20f884cac2f050c2548124ac2b170c9b452bf8b024afa3f0c7e111351e463c88824ac27058489c5611842a0a94acc560fa93a0312b06c0f303f6510ab05d0532c0d58261128382ab3f567c1ac56078be61a6c1a956058b665802b01d6030ac615ac74e56039d3e15c47d553bd83c24ef2b00c6c906921beaaffc37106da0b541c155fdab9a3c32afdc4090edd57e60c68bfa908318543218840abef190c42655d7a626055caeb55f580a601542d855f38c12098a3e1c1d30f861e723b9c1af0ee65412ac4c6312b1157c604481e6a5671b342ac92b295d728bc1528a4495ab2b541528aeaabdf107421f55ed82e64b7aae6d5cd1e5157ae0d881e6abd318c42da86b90b31579e1c99270a783498488693c0abcb3ff42b88ec8abc745d40d34319812203b40c48318abc30e6c1d08ea8a5eb4bd409d50a3a146069aaefc5b50d721b72aeec1732b05576e1558a36ab070b6cac155d98b6a51caaa7c3932a9d542e112950aabaf102494b557183ca55c23afc7c50ebd06e616e81b8abab08b41148032aba71214a5255d18eea154aae7c1772b9557361ce8e7cab970e1c10c8356ab93160431d884cab8f18ec42f43cd80620f34a9e5541aa82439a2d7c6d30b5d571629795c38bea0d5aaddc6352b75570636981e5066156fe3e8823cab7b3c748f08c36ab77121433255b9830e38ca2f8c52f0be221eaadbc177154956d63eb884b04f2199c94dc1d1253556ce2d992a0ab63193436585acab5f1b2cad6c55b2909099e2fe860904cd56ae020803d04bd56a632a8397202d569e23f8419109910be2178668ab4b108422955a394de0e1c52455a1a6060612acfc69b109956762fe8680ab3750fc83e5599815e186411e5597810a01fc16155958202030aac9cd57186e064c74e442b83323a721dbc3b70855564655882ab1491563e101834eab1b089416a837306dd49c61b99270ab17107c29850b98c6a42e2ac4c5b50ccd561e70e8f0f0a4a3c32ac2c6532215560e1c983712b03181488552dd9a7a38940c68c188893110c224860a872b0e5496e557f9c663a340c48c28aafb4b847bb557b883a14ba9a2d345019d55e6a4e80c0aaef2c6ca825575a8aa025c13351e18202031a78dc5f90c061132577cf1b06dd2b6656c8aef032a4782ab9c6370ccd55c62e2956f8d8a16b281ac391206943a601590e8aadb101cab5c06d10061242ab4c083010e06a28f0caef031e37fa5f8cab70676297a5d9d1e117e206540cb8bb295df33ec0c58d1095b339f469e81871c492b265778ac915b1559e6a58e33031a30a2ab2c05507d200caab1c20303cd4f969f286dcaac30a5c14a865724254e7e0b18144a5a740547bbc10303513da60f2939e95df0abc1528aee9cf71b4c9694b1f963e0e6c1ce8e7a9e173ddc6e084d51ed12c9604d9064963f3c2c1cf8e8a962f2c9458b854b163d2b261558ac8aabf0a5c89f829eaabb00ac06d555b85c2544c1b855598bbe1632aabc1df05295556a1085df0b155546a9e8089082a5542aa9d0f503cd55460e7858caa9f40f4aa6c605202d48f635c86310b6a166491e86dcaa9716cc87355498c2608f2aa3d0f52a8b16348178590aa87189c126858d0b22105489e5541a7be1b6aa9fc0fd059954f62c89421039d54ee210861f23b2522422945f7883a17dc4269149107e4162a9cd1bb09361534922d245114154de04b80c4aa6b1884341553385a6070c0dc553183ca545c19a832d005e54be0b08144aa5b07943699369065a16cc19b86dca77b194414b93bd0b5954ae2d98666aa5308ac84e55278ab248320dcc22903be06e2a92c6b70d5e1fe43fb8763203e4c7438754738c6e51caa91c1e303715486a89939aaa3f4c8c3f2551d8ea21b0c3a151458ca24da40f285b32289542644785ef2a11546e112903caa330884310860aaa2f406c9b4951588220fb2a89c029005a05f2913c41d0a6a489a1adc6ff0c8208641c6884d0fda20fc1ad869d0a5d4f869f08666844700a41119454aa231f5444d5255a4aa4332a73d36b228e21fa9dfc2d1277d422e2c0908aa6530ff4994545d82a25172033c0f100cd51860269460a8bf0544a2f523f8d8248fa993c159264d47f602a91fc8eff10043bf54b1880e539aa4bc60f292d)) (q (ReplayFast.packedGroup 6 0x4ba69748714aee31d5c85b576fa67e412a990c49b26414fee30a86af0b6a4fec90545dd8bb61774045576d9ffa337c2308feeaed733642328feaa8131abca044ce3a0063fcc2308ce2a66f106c99b576998b2396c0c68d7aadc718fcb7157678c9a1b2cafa572b8c1e1abcb9594808fc319440f285ad256d0bb694c87e105d9530602094c08447189c0e28222aecb18b489957638daa0b7435651738d9e45cabb0c4cf09a637eabafc0c1018e1884a4e47a7829e1e9abaec39f1f15120602a8480ad470b44b51566783a2599a8bed17d217944de16d81e525be39ec89b832d2eb705849675759824e131ababc217071a2276320889caeab17bcacc57538a6a482a397c5ef0e5d5d4644791112af5562e24d958aae9f43f48728892ae9b1a3c38750bd8d8242f2b4dc6bd0e5d570e1c4854d0d7e126c0bb85312d36570aba5c0fd0595582e381870f112e223cb0597208fcf1f9c1ac50558d321a2c349869b20a957be30a85352bdd4cce1c4889d913a5d2c3479332ae974334344889cae93183c38757478eca229c42191492a2b0e2498d45ad8b6216b41dd9514a75f1b3c38385ff044208b416493c30d5a54f41e7933e845f0b841178370817f527405f510d8c8244d488687f70d124eba3d4c41d0f515d161e784c48f5314dc29687a920395a6680f911109361534b4c91baa17b18ec85e52918e2e4a4433357438936153435f925ea54b14ec30a92a4a4eb49d429657418c820e2c397567f8d3a1a543469509871245768ae967f2a121c3ab9fc041007e0c1ab9ec2af143d4a6e367973a90c718dc3078715112e1f5c153886325364cc2b9dc75322411e6e025879aae731d4c8d057378c8e44a2b9ac69d0a614436930910d22695cce76c873b1da959ce3819672a8071ae4a0157318c121132b1dc0fd050658eab97d36914d15cb61c68a4895cf0e2492a4ae395ce1544571572b8c661adc44b8895111e212c41b901f0cce1b741cd87e49d93400c2b98ec8a4b7444492d5683ad0628fa961c38b25855ca635f8a02ae4f4314396572582024d32b91c54f15154c6e396872b0bde4c6ab90c2192bed417629c905cae3f18cc396571d89365032420c53b10815c6eae5914729015c662048770ae2f19dc305571588021dc2b89c04d0096166ab88c61f22315c3ea9283a4a8131ae430785b528115c3630795e927fa1c52b85c63f0a9e1c9ab79c41f2de54c8e35b93232cdd5c2644b884b28e55c1e2e88684adfb191cb7e57058ca611e2b81c40f07e15c0615590b8adff1b1c37d56fd8c36174433e52e3a5c609a20c2c11b013a0612b7dc33b07455be630a853b0e255bde1ea844ea78b185420e93c50a595bd619d86b10db95bce31f9538ade318cca9c56ef855e42e2b76c6bf22455bae36486faadd314e4b6156e78a9a4802b72c75b23d55b8e35b8726adc30aac1d356df836e0cc2b6ec74d239d06062508180a2cf4c148dd479b83d6459a00ac79b0f820052b6dc08f019552ae12994e0a2eb0934a134ad781fa52ac56b80dea0c3039c830917528ad5b661bb9364adaf107430c80af087e100496d56d582ca4202b69c39f1ec54a0e0aa810b25055b4606280c72a6e478497c802700fe04dc56c56cf8c3e1a02b66cbed0332344ab65c0c52a6e08c41b756c9804e5b1e03f813686430ff419056c58c9244a293dc22b24f55b0e24d854b22a55b06201840708754b6e29b92daa76741041ea93b2ad7f152c90056bd8c3e1a0ab5dc109289d5ae620e884cab8f1c04ae351198e124462215c19308550f3631283ccaab708bcaad54b181d652c200bc3fb002d5a2e2ab968aac6b186cb1a459b8d7a166ab18c61f2c614ade38292b6aa470b74a91536f882e4dbab5bd0790116013c23d41bd807206f2b15c5c32411474e8e98ed51a4606645fe511f8ab2447a43dc6cb2c5517ce41e884310f645242f98358ad6b188cb1153d58ea64f52b59caab0b6a2ac2b58c5570aed4f562ac93d4a68304249a056af84320d4a85cc61121715ab6205850cad570ae4a7256a98c9211f2b53c6330cc92b463088ad0ac6b1914b1a531d910622043b1901f2639495e90483d50b66495c25f52ad8c924ab28bfc14f22fd5a962448466ad4705dc1aa56a18e06190410c884cad3f20dc34f567d8e0a59f2b4ec5130aae15d295cc65725715a6e8a488a90fde1d9424d854d0e5e5a662f68530ad2f13e436890a4ad2b195c14b56938942144c27b84f90da25a4685284c2a5074a0c096568f84420deab46c5b520915a2e25096898a260faab43c1772af714dcabd45f182ee17c2578c63f15e15a16110829884a30904128860aad0728f49628a42a553155c954568194c64b1453453f7844a4fdab3fd15d24a959ee10c967aacfb195c95b45ab8c8a1b442e185aaa96b1924a5a567b86a6451c38a5565aaca16c2b3cc60f0e294ba69748894acef05dc29552598836199492c8466aceb482c86290e0a77b08a49de56738432217ab38c5b50b2d59be35b9122acdb219cb35d051237559a631991baab3f085c309959ea9c7025ca715335871a190410c9334accf032414f485f8c86106c42f55f7883e57dab32c6cf234142b685688a2acc7181413256618c36162ab2fc62104c5597630b87fea63b4c7438a53e3a03e414c9f1565b8c4209922cdc6390b3555661c69640a3bf477c3885551839e) (q (ReplayFast.packedGroup 6 0x25e43198021051a24e46ed89372c96262249cc88f203e008449c964b1329015e447901f004200fc02194670f02472c24c853300ae24e44c086bf2c89015e4479111083a015c2944979804236a449e864112f20a344c28ddb1321227610c889c92f336a4020896ba08225aa43fc38d10fd259e89190c52cf1252e8af872c929318cc333494784560e447b449318c66439a491c041008649fa010d251004101f68d582350705008601089310086251c01f946713161afc03e88a510960104913858f0b2218cc2d9860d0c4e199c157892c80fb01ec03c807700fa02544a3893122861c9c4ce863323da267a010c043128e00fca338949232a183c0108921a3a21c4a010c07b00f201dc03e80951262225c447884b203e450c49180210c665bb4b8f8921070a08848a240218042545c4a391ed00f601e403b807d012a24c44c286bf0e560e141c48db312a5248e4988923130646c4b76899a9293251c021803f28ce46ac03d807900ee01f404a8931007a497c4a591431306252435f90e12dda1acc3938979133658c44b39201131d252e021894724be46ac4988041114a22844258763207e252431c858f231a16cc873894aa4bf4e4c4a3498f928e24c43198639132247b44c75251928e150c8e55227808646344cf5195928e0104021918d0b22189c493516780925aea84ac6c50b961bd26f2c51f0eb61bd24afc6330c1e4fd24a8c389277d251e49889090d6e257c1468df9220e1abc6f285352ea64c8444a883712a21b7419b833b05b65cfc4a3495192621abc35b807900ee01ec03e809512a1379648491070d5e379484a926092a314d4900925f2cfe2542883d6b5121d4256498890900f201dc03d807d111e407c04a966f1b5226426fcc043008237a62d9858e9bcb5ad448489310082010c2c785911b5216cc31389272e5624b26edc41d0a6a54e24afc03d0086257c6ed897092bf24c4020804300f601f46ee96b50b1e36a44b985b30bbe1f644b586af0c660a4c2998965264243c44b1968b12bd0a4e35b803f0086131c149850112c61b6c8b389649bbb00f40218ddb8a82113a456c337115936e6024921c9b674b7c16d910f03ca1b4c8344db186764f826d4c0410086321e30d8590926324c448b4b3d8c2a489a498c9312b52158c4454931926256a24b6c6ab098924c601f8043098e159c44549298d461312492c2d124a1247e69095f91c1923de316826291e32ec468a818919fd23160ab8d48915f0e0405a48ad85a65cfa3ecc041008618342c8458592c615344b24475a46e1b8204fc7570e3902562a495a9013e022c1468094852700fc0218513098d0a3601f80430187144c8f140b585a6591a050c7572329027e2a495a9296e01540288549220e23cc2a688fa812b52dc02bc8f70a9a23c2022c09f0c4a027c30d8de9008a37e405080b4808b025402b8bcf008a027c0238c87009636cc10285830b0a37746d88435123e08dc6dc80fd058d02d604a8057179e24a44b680af11890256313809e80af027c31380472912321a022c047190e01145e780f900ad011602282351ba6011c643804b1b660a446ed82831b7208dc6d8942705f60e6c6e24057808a08d40239325190d01166e9809f008e321c0228bcf01f2025412e828d018501160258db303b20794ad48047190e0a446ed82831b7209ac6f2800900ae016c022839f073636a46e280fb02d611d40459079052637e46f480b501421f6223ac04b009a22bcbbf88ac852710346f484351bb90a360258db303ca56a404f804d0c5a24c4bbf8924813f011c643809f01f636a407e8db9009636cc146831107423712146c047190e027c07d8da901fa36e41cf8dda813f011c643804b1b66379459e828d013e11d457640a1ae96198c6dc409f81ba00ac014809f01424254af883ee851b011c643804b1b66379459e828d052651ec06d574b8cb6012c6d98047190e0a0c100974aa86b00d40239434a8570204042942b20c942fe85f926307e55f3e382870906fd5f3625786acaf97091493557c989a25f023e1c7c302754e3e8b7878f271d5f1e085945ca97b0424a2e476b8ed645bca5e538fa71e02caa5ec18929795f1622c855ea2b3101c24891590a115f0e39d95ad2675424621b9090abc7578ca2b57c1821e45fabdfc38914d14d060a49340ad770524b5d48218f8a1e22066c491019a208258ac4d322fd2c0e0a784d30a192bfe58a8b030a722bfa58ac5370a762c52bdec16d20cd5eee0af92ceaf2f0594bcb534788c24d1abdcc509105a1e5c09f57b7880e45fabdac05100aa13eabd9c26307055ec60cb814b034d5ebe21b80b6af5b03fc83e57ab81f641f2bd4c0f5034d5e9e0a6848eaf4b0964a4457a383de074a86cc66721b25d22442c88507015e8604281a8af3f03eca1b55b7ab6e26fa974c18b030e4ba2bcec33b23395e6e0b58f76af3308140f355c7ab8e2a92bcbc08303515e5602e84f8af2703fca1b538f801e4e3abc8c6d507265e32bc7c4a10a2648babc6c5590e895e2e55b8ab30b6a2ab2bc4d36f0af95e1e32591f0af0b5e14709819118015e160c5819717d15e0e6b38d4104ea31f2bbdd77b1a4e065c5e0577b832a5deabc0c60f21e15dfe8a190e50b355df635792faaef7066460057798c2e5202b04d60906d55dde13194ed8bf253b2bbac38320695dce15282af1279) (ReplayFast.packedGroup 6 0x3b4bd847e18da61f823cdc0390f352686380972091a7061c469426f890a09ba4cfc70924f5267635991b493371cccbe145ad8c0616b24ccc5372dad265e357970c801b052400640438852010a4cac3911b6507ae0f58b6893231b34bc6498f81ca5b6a4c5c2df2c2d0116024804493131c0cacf41bd83e606f24c2c6d32a61260e31a96a493031c04afb497d8c264f724bdd5e12b9925e635b951e92ef053c99449738c22574a094c01b082e083c8b64021860245d2006c1090251002621a800d0ef602cc0048013004125c62d291fc92d7093ca7049658292042426a88cb2881258e751839d1ea5256e82395a092af1d8c3f482d126d617a41a949538d8e505222ac01b07aa129416490eb017611524a7c6bf2a11251616d8709066a0cb49aa8943866a0cb408f952e927f0dd481a493da12e5f3249dc4a10a2a130249cc5f90bfa11f249bc4351d6924d629d920a92670dd49ad492f82b2055c36f4917922e15fa493ca2d144e0f7c51449239e6a3afc1d08f6c923b484423d94ff26f1245ebc984c6921f050427c447788ee11c4305490987020e0c1b1830692070584a38935491d30b4c46d47b189aa1ec246dc6d528291dae01a876a91a7039cbe348cd81ce578a465c787101e461c00983e091670ebc1fc83c6915f00d4078876c915b00d4072876090bf1284363918a90b31c2416a94168fb3020c04085de8cfb1aec31a83df0b6a165c42c84668c87006c35186f528a20844934460d86564af419745cda7224de422782630b0e5392234c6b70d7a2c82228c55115210b2e01b803517550b1e24d854b0a725032149c6351096207c242925884df106c31a846681bb184c10a82a70475029e6ae8193187501e603c8ead07363a4203cc3a12da501de364931480af053c09e4043845a035c05340418fde45243b2889b0a5e179c389403f803601448c1403d8c3e19142e6867c804300ec21a84012485007e2ad83ec8037007c00d80432501006e00d801f2d6a22ba00dc057003600846ee89768043007c01f8041209e015c00d88cb220e266429c8373125e00844a296110fa2225c968401d912e1c4a00dc01f007e01048278373220e4fac3ec826f072646ac367802123461bf403b801b01b256b4459801d007a234c4668909120623a410a86af290218dcadf8897292e064c22e8b351099007600f807700f200fc020904f035209bc01083732346007400d80dc84df0e4c00f86cf007e010482783732e720084bb9860d124d00f601f803d172e064c63740dd82fa0b1a00fcdf91b52007c020896b01ba007c46d96b5008209b4820897284db5c249b640dd804236a400f82cb11b65ad44a1893d126a24cc359863528162474149837f08a101ee359967a803f0b2c010801f126a36a44bd86372d6a25f430a88db0082010c9b682ab112e212c6f48666803f008446989232d6a243c30888db0dfa1acc38784850c22190c20d8077059622b400d802101ba236c00f807b112e223c40f884b0cd219942d9826f08d22cbc1eb885f10f609b40f38cac84df1214308803f008209d4137827310be2d8c5be8b3716ba0c441738b708597015c1658916925b0e4c1bf42cb92460b2c155802111a5248e6d4890292431b3cad642cbad6a243c16588c98d8645aa165c8db004236a432982cb155e24f419d919d12a6156c88542cb91b61acc010936d112a226c41b8767059624fc19d95df074624ec1c295ae8597236c9b6889b0ece223c82988971096183c03d8079069e008403b8da90596116401f803d008651ccb129483081223246998f07181e0eac0c9843502a21ed2464c8db0676255c460c6cf221122fe24d852e915b015c48b48618d9e0e4c8c746ffa386172c364874f134a4732306c0212ee60aac48e45f78326061c5eb45858e3a18ac1bd443185b60cd2163c03f007a472205ac7010bed01f69e892630ab20fb202bd6b500ae02d44cf85850556015c456807d00ae02d44cf85850c821bfc0108077007a010c03d8235042a184c1638f33183e2db43068ddd10d625cc218886080fb22fc03e460d8082010cb11858f0c1a54aa45fc057016a267c2c28725004201dc01f804300f60b2c3ae82ab117e519c8e5898b132e158c2a68d3e917f015c05a899f0b0a0aac1c587250eba00fc02188bf03260e9c3fb901f219e1afca33898a917f015c464489d886e3cba03ec057016a267c2c28725004201dc03d82cb0eba0aac44e807d115b248c496489d807a304205ac0b50b0a015c45f889d0d6e5ad44a788ad204522fe2c280b52ca2227632d80572d6a489c4d0475585a21adc99a40b580ae161444e87552d6a24b44d095ab0c420a84a2580b5044a253cbce895a8eab227402b8755125a18848e047558c3a1d5244ec05727b224b4310889d2382268244ec6210b0a015c01e80410d6e22744ad822506e6098c4a7838b2c8a0a8419d915e913b1adc2c2805700864cd41689281129d1d563aa871e8b0b008402b96b512851146316803d0082010c13384508527008403b803d008201ec31682250596098a146c38d1139015e01e8043051a113c021828d00ae472c4bc8633008225c43578de905250a36146805712f218cc2a088bf12ca258c2c286bf2249015e02b89790c1e18cc49b8ddb124259e429d88c092431abc4908994926f0a344c085350e25015e02b888f203e))))) (q (q (q (ReplayFast.packedGroup 6 0x2982936c2d506ea2bba934c5b324bf1adcb7a52598a725d0a928c5b32de9489e24d84d88def0d2437b51f987264e028f6d02524f24892266c6bb218220dc95f8597099a1b6a217c633042e0abc1c4947f10c64ce4434842ea3bf14dc73351c38ca208ac1c881e525be2654aaf809d053d46c610b9332a32b082c1088306856f035415b9684a0730e248669039244943ee36a86d32141411601a80ef225d312607d946896fb1844425842f10991bae0a786ea95bf03c4a7949a386de4e6c17191749327043c0bc498d855e0a9456f49878eae4902348c215083a584430c87d50d2125fe35f86bd27de2a4a3e1c6890d2a14e45be43038e261c442f086892249005609384c080230b4c181400f83da00543c280cb001e00443e1496188c603424aec41d0a6e14a21aac69d06a923f631c969a90c7085c31982af2ca6552240cc5491032218c55586cf0e9a4ed42fc874090c720642a495a90d9e290cb9d8aa70c1e218c554875111924a9c54383850726152c5348a9329ce146495d8a5690c720642a48863150e152c54986cf2e762a9c357860f2b52290c45e93ef14d122f61c3960a90c720642a486cf2e762a9c30788ff2b52290c47e8653290a442c1c28a692e36149413c48198a9220644ae9387070a498c326910b2b521b3c45e8a390ea21d4c5368a6b0d5e183c31b82ab135a14e400388632662226c51185b30ece0e8c950833b149922f64b0938724c656a445e4975a3b25134b19496f82ee14e48ef48bd89360e143a88753117a2914523860f2902223c8889053135205dc29c95c4917b0e1432686cf117925869c3838524c6193488597672b521b3c3a98961147e299445c8a9492d31074ba98535281d258687d96890952078c798926692bb20642a49387070a498c326910b2b521b3c3a68753149229bc5589591043218dc4de81772b961fb43eb95b5260e1844492c0c923ae29fa40cc5490c9a442c93195a90e0e20643a687510ea629245468a6f156a2ac42a5950d1532230e4748a5c903315249c3838524c6193488595a90d9e230c40c854b147a298c3a988b91511230e2a49387070a498c326910b2b52193436787070ea21d4c4618a6b147229b447491b91499230e45e8a45148e26a430786af11d205dc4928a36917b22e44dc8177117714e43af48b9843218dc155860f2b6a1fb444b96af104f1a3cba44819947e2a0c53287510ea62a5c54a86af0c1e582a0ffc1ff2bd51d7eae591490082226c8ca45cf83ba173cb1f445d80961d7c0f54279a0aa086437e860f0c6e0aac3898897111e226c3eb884b109a414c3b3827b04f25894b1495cb074e0e8c075845d03e2575a153c2a72ae51f4e38096b887830b241e042ed8d660bb200ec41d2a7100163e9801d000a23d23f8c6c70a325b921f0c6152361001647e800507c11f1e31c91ba87c31fc41f085390f8e174440c89688f8f1fc495a920912ea25a435e8639224a1d6c8e5854f12b90f8646193bb117900163f8860f000a1f2c447936d000e25bc45c88bb208622f2003c5390e25001647e87f12386209c3f885b3000a001c03086c311921d4438385b30a3e0f84824895d0a820f541a4834d2442131a1f0c70707c2258425094c513210f862a083d5208212fc26384a505fe48aa002c6310009018628f875100bf1b0c37c400792ea486c90c898d209225fa002c827203e001c002806100be1af4b8591bb2c8a224c43883e10f8e074a4b7c0350072253615782389257174495048c78712433445087e90ec61c443479044803b1f4c4c988c7003a25bc29c88198a8200ec31283d518923e4200ec53b0c2a00d401d8993003a4b6a3f8c6150a6a00748d847d391fa24346b4899327b22abc2a18035007200ec3f8892b055e184c463894d04721f4c40c92db12de188c624935a929b4f6455787f112560abc3188035007214dc11c896f0f965b7480f89a32376486c4c347f18a8618acb6c8379276a231c4aa894d13460e243f896a2a3a3186496d443d8c421d6c8f485dd2335106e01a803b08361844242843ca1cb412487290e0a3971744a3e51c3a412238a8e0c6b32dcd46d684f922aa36300d401d841d0a6a11028d5c54306f135a63119770989300d401d803707aa41046248d6904b20c04a9e8029005a5b1c83651a38a721c4c85796c2a33b189c11283732b1a07348219574a32b1a34388401d902e0072001c00f000603ac94b9186903b1b041ef863b0a96107c24d881d08cd463e7f38435189d462e0a7815519e5006e00d93ae8bbb006c2ee4481803612028c1c01b2edd460600d96b6a2eb006c956516d803655928b5c01b267d441e00d95d4a203006ca5c42d780360b5a285c01b0a1543ae00d926ea107006c936507980364cba82ec01b2619413e00d91f8877f006c1df502b803646027b4c01b22d921be00d886e9e63006c8804f2f803643aa164c01b05913c1e00d90829d6b006c83c4033803600ca045c01b011537e6384817e9bd3147c609c75b25752276609889d1e7210d4798489d88722272609cc19182a10cc6094ddd9e323c5c2308cb29b670d841bf4da98e0e5952656c01b0d520b8c170822525592df6903852a96e35c9cba44b6d8caa19340f34b69829a04ea5b1c14f09a611848ac4b5daf762cde25093a0966b40aca6a4b2f82ee4172590c0ed271d01ee168807a934b) (ReplayFast.packedGroup 6 0x51746c38d0d1b16213c63d4d378e4a41cc76b8e11109e329a690c4932ba2517464c4d199a4234525f9d5f91a6d2f168b586ac95a3183c3098ad08eff34641e88bf3178a1dfc6d14dab9b56019e21b8066a25b105c89651ed8c4654f25dac037007600d45da50a3aaaa071426297670591328665091ec9f0b0e747c24da19b42339c0a68d129ec30e7c1d08f609bd710e4851426984d237aa640cf3108f10b2e64082ca80cf13540334ca181e632828f6cca101ee03bc5fb4abd873e2af2562c47b081e57ea561c09d08fd2af615782ab15762b0c5628abd0d7247b2b29cf1b202d238e2ff97308c1b1b3c306441b91c6106c47355f7ab525132370ca5506762a82330c65b2bee1984331959f158e1abc3878895106e1b82b23ce7d0cc63b5ab18c4f3284d588e3ec86cb0c9a55742d846e187421b828bcd1791e99561e5138a8515162944157833b2b0d585e155973cac17289453e8a7f149e184c23a4c999bfe326473e884f1cfd57ee3298d2588fe11ec21383f0996b03cc65a4cef9a4a347265eccef1969039e07a80e7197957e61d0839f1a8957de65a866c99d305446744d379a6e0e74699466daba25f1c33655f58e0e1cd4af1c35d0d5933be07b8ceeaa3f083c3d850a3880a578c8514d259a22198c6924d4f9a66198c6a7517987423c6273cc039080a2022067c8ad1636033a736c0530402022a690ce8305ce39b2165ce791a420b2c6358ce71756344c8bc8d249cf303ac07a8c6a99032e7c64082690f261df4a8f8e791d1a2fb48488c9aaa3f3b5c653909117fd32065cf951f190157c60238c84abd74b3c71454d9886a5364af1c77b100b20141e452e38bfe162a68cd2e31a320ebc68d55e182a605547bc48c585362312a79c0f101ea3002971cd1d17563464635808f015b10040564da182a605440a48d9c993f1e4c3be94f297e736845f992e3193d4c960279324abaf038c5cf804f0115529e0d597a29feb222c8b992f687ff3fd480283ff1fd53fd620483fb1fe939e620481fd22cd328665080ed01ea3052650cbeb01e239e25cfcb9f194203c40758b9299432fdc0728ca0973f03b407a80e7173d3c96784839d1e4914f6292853ca8f7529ca3d55d59a3a31ac6908d23109e33e2ae9d1fd08f91bde36486f6aa3f011c01b8bc51b56369c6ce934902a6547a8bcd091081201240a681fd22f133a60ab814b19d1203626a880caba333ec69e8d3918de213c69f53178e0e05146fa86cf214d32d698b84931969388e103820d060d19b66ff8e2519f6388c6c88493295d19ae33685e10cd5436630786af21b1573665c8e811a82234c7144ac1855e0aac56055c3882a0ed42e283eeab7f17ec3038452ab5f0aac56255aba32a568683785deab3f0abc5185573829a33daab2c2a123ed557ebb381c7059154be35295f5079e0b5a6b5c1512a5d33be0748ca08f63177cbb3808a8eeb0154206808a8aa733bc6828d751aee052c29287b1034e35ac3d6955d0eea11642a94cf599ea361c6b88d8b1a1a052caae8525034e1164ae887ac9beb1c1c0a28735274937ae5e897af1be935e66bc8fff295e37aa851c237016d04be0a890a3025d557692983ed2a630ef42624b0380922c0a6b8cd8b1a1a33d43d88d70a5c7023c971552f82aa05246d24cf18296056467845e58bca0512636c27104ea31b2a95c61f2265547e861877aa5e721f49798268a48700ec921551d8d521a8419753758f2e514a8c7c15f02da13e2774c401075e02b2772cee51e1a07cc7744ee583ea07e47724ef79dee07b478848b3a6ea22ca861c1fd2bf5196623d865897bf26ec0578a3097bb1b4427d44758d5e0cec23a948091e3430c478400f84e6003a4b2c189030e2f021fccbc317be2ea45c88bdd17ce0fe423289649f9f2e4c5fe8bf517562f145ea8bed08ca054c2474c47988e463c7e74c47886e10cc623550987f6117c4b252e3a5c602c2a70c14f091d05e623281788e97150c3a586c30e3a1c842fc862b2a3a1d042b486f90692547a626d4e12a12318c2198c4caa3f0e4c1bd5509886a10dc7f054e19fb6316421c9000a97332e42308f36a953338c231845f19a9529e63e84611ae5525e0fa81f91dcd00262008008a8f7354463e8d0f2f4e33da1e5c3cb006551a676c818f1a4d512e10b86172e9a0d4aa20c74f2df950be3699356a81b3cbc86953dd84424ade313860a908f194495b48458c2e5d5a0bcc0e512c90006219840101e212444128823100a45bc00094a8802714f44238845100a1e8c1e2801302f106ce0d981ce853705540ac815b1a25028e04e80a305354f4620581590a194f3e07d946f08e6557259bcb372991111e223934c934b03d421b89a5032e1eb43d7879722de529ca1753afa74a50424a7c2d10d66253a181d25b111e0c0a9d0d7472b854e3e7548d63030e391a99fc17714d54cd6adb8a70a667062c0c38d84a65f150c28f93cea653101c288532581fa022a986d30d177203bc69c530d81e203dc5d64af18c662bc24c4c98918c22efc0c78be69313262473181991a1526260c681911b09197641f8843102e1f448a4843f2b3219744c4530780a6081404552bd9b1a061c76e4ae58c6e18d43188ae4a55b30e46ac81931d3d06063638180a52f38a472d86631cd5301601d8039006a301293dc15302b635fa05ac2170c3202d2937c529083a)) (q (ReplayFast.packedGroup 6 0x1c1c04c86530a3a159c12884af09760044bb29445299657ec23f86cb20de44043bf401184a212bc383835d09261b2c83781c30efe0bcc008449386ba026412885210ace12bc28e95fb125a5c141f8802f278604da1e7c19703162f6a1aec251095e12ec28f851d0cb60b5c1ae425f84be5f321aec6272aa90b5e38386cb20de097e17b877e84a302642b3825f04a257dc9be42679a6a0e846a1425184be02642b3851f0a3a15cc329865b288a532cafd847f0d964e1c2fe84290182038c080826726ce56aca5181b106223cc47e781070e0e1c9498182d704a25174249855285af0d74653426784be02643298567299611fc2fe851d2bf64e1c3a682591a6d097e2b3851d0a42026413382d7125a5c1412f86cb214224a212fc65b0a42147428f892d2e0a0f3c6bc825f0b0e530431380d3214535e61079324879f24b402786530e0e0f3a688c0d32abd0f3e27983cf256e551c9b0492d88de34446d042d78d9e099c3a6851f0a3a148404c86530e0e196c49682d71af244241bf92b72502089ca9793609af317f421485c9264a56ac77642d7a27a0b5a496c0990e9a4424950837e84cf02642b3851f0a3a194c32d95fb08fe1b2cbb393870bfa10a449682672b56528c0d883111e620b241918f1902fe4d7a496c5670a3a0264afd874d125934de2c884ad2bea3caa496c65308fe10a43049767125a440483782c92abe548a496c92d270d2fde5fb81991d8d3446b82847b04ce081c9924d0d9772065c6ba4cf5a40226ba04cc51f0131329e8bc8e98993334dc74c4bff8326065462747b39cfa3e8468843f9817602f43d9435daa9a384217cd0812c120dfa04cc5670131098612282570c150266383865b013212ec31384f32842164420b85df0d96070a128cca71d32198c64c41c382d2427c17c97cc830704540c140b1a12e41ba04cc1c30e0e196c290851d04a2189caae80b101325d9c326938710f617246fa87b104c2099412f82272b550986313949d017a088c16483f881331474313865b2aaa0f5405881c306ba2ffc3ec86ed018202641304bff8a3a189c32d955507aa0d74a22852104a209a40e18223095a16340e5808b01720fe69af8d0c86bb1484128857304d2147432d80b12aba070c215825f0dda0b2e7658bfe84d31c1c0a286cf274902c628e955d04a215cc29081c3046a1c1c392865b1d8209a436597670c9a4e1c43d85c90b62022c99280e3020210acb7b8223062233a418e936120de0d7416481a7011a1ebc8b7878f01620fe4a3b938b174d09a631382350e4a196c89e92a10b1a44e4283820719d210ac99295d70596069c3d7916f0f1e3b2c6bc826919e93b2e4db85b513753b067e79387227a4a8489c93169bab1ecc0604d719aa6061c71d4bff994210ac5ff8d7128ba04246ea4e65886e52623a4c9290e91094628e852103861c1c12880972aba3994365976710f61724981808b1a1a02f41114e658c4e025c28e87070cb655541ea94450446541c6864e119d423eb40ca8d5a9b574f0ca1f4d879cee198c74c4251838609446d08d87218e05fa6d0c5fd25252ffe76d8bff1d963b5c6d58ec09b0f17e4b31425183861c1c12886cb2ece1934313930329b63434b7b82229a1b0b247b0425183861474383865b227a4a8431395552412163411182071a1a0944a6d83b6859710ac1658e989a1b148489c873916da5234195442b8856564c0ca8197176110ae5f7842b1a29070e2b381c299df33bc6868e65030e361a686c19503163432677ccef1c22063c76b4ce999d23682ad5c5872145551e113916aa50b103c1f94247848e4a127e7c1631be9329e7088ecb1dae329c4278eda8eff05a4910435dabaa3f3c3bf818d033238320e1c74d03860d7425d928086bb12bc290813721020dfc08b95f52c11070e28e865b0386097412c835d2a8e0bc4950927f095a56aaaa3c70706fe50fc367910b2b060b6c301934d29434d84226435d83860964ad781c304b20974383837f29421b2c9c3835d26c249faa50c65b2a8e2182973c3a1073e3d620e1c7070cb6070c97391fb26de0bc4365936125014b9e0e1852129424a8497355f3895a4f0aae8c62d08a54b9e1bf834f044a442c10492e6a943070c29092a1227141ce0c981951741070e28e87070cb6070c39c87352942574416b9073039a189c940830704c6089ca97466d95b219b216bc6ed0bbe189c93f8eed00e6098c1e793612112089c16b837eaba3147429087072a3e0934b11927f063a4d82ad7c2d3060d55363318ad8a9434a8483952e78bf2098a0e1c1c3095a4f0c839d0730393560c1bf41c3a0e625b449487490c0a0dc41bf8307038607245b6832ca0e7189c28e865b20e625b449494a1270e553437692e6a9431c1c6d9873906c20c1cb2694db2941553683984f2a5cf4e1c89e954d04c541ce25687071e560d8c36793609f4306645f54f2ba7860dfa73fce7f07360e847554e7f9e560e7473f4deba9ae0edc6f54f85855e56ba7b0d745006511f6798847c9dc73b8c78182e71a693d363318fac9e330e4c9734abb855e0aac55d4dcd9aa60f446e64eed8bfa57ca6f5c4a30989362e6198fa11dda3e347ce8f1901de37aa6a7cf0f1c3a32c44278f0c87830f040194d2182a2348269bcf851e9934860ab8d4e98f757f43318f608ddb1bb489644938e4a124c69086631a6e) (q (ReplayFast.packedGroup 6 0xb2c29d82cb0a6e2a8a0e1c5610a3e070c2a480110e42084440e4245850e42aa108c51d0a4215a42ad80110386196c28f8211128a47842838257048a5154013939f0a3e156c2b485210a3a084400881c30e0e25148f094450202095c73695790e7e142c1954211838600444b6865b061612bc3a482111b561ec23a4d5651d0238a40c58f44861700444b6865b15b2559491991fb0616452a398c7310e9125b60e69297031624b24a2c3cf1d450f2e1e78e9c85af061c6ad41c3879612e40089241128a147c28e865b079612bc16b913d095e0b5c25d87070386550c971873d061125162b0801124820f2c32d851f128a12ec257841705ae177c105870704be1cf4a10927f0bfe0c224a2c0110a3e158449692970ad207340c585491039247e60f8c670cc631621e5c561079510a648f8d4087970f2c0088429216e196c44594908853147c00883cb0ad226942a4842910390f2e00892410795247e6c786631af520764dd89b5135e26cc90189bc8797147429085690ab6147c2a48011123e0f2c4b6881d15fe1cc424282ca903b25b44da89af0a6a26f21e5c0110a02452c1e5933b10390f2e32d894505e62b6439883cb246601e240ec50108520bce4d882f3136a26cc40e89b6925b40047a2866320211cc6398892d1a39269612991e092db400417996432e65247ea38891e928b251479c8ec7073e3ee24a2c2f315b24e3c76c8ce11cce36246fb827520c1247e9648f2a91a70aac13d47318e621d22214d77b08511ece6a086631b1d09a6134891e8e93395c6ba81871d8d1cc60ca818b1a091bb67668d7b030e396a214c2691db10c3694b81cd030e35ea184d5ff07010bd66a081871c5108ce6ba8c55031a395a0e6d0771d0106d60e691a8825f06540c58cfe80cf0bd40da4011802212bc0b4812f0e6a425c119401180221bb40338653221605fa119c7070d590776a8991b301a705f47988ac280231d3437680110cb635e412880d2820b169419840d380221d241c080670dda10a42b6851f0a4214742b986530e0e196c0828731025e1cd4ad480d32966084491994c5061a4604688830881a7013c0ee82330d560cc498381e301a60b22119c04f098a1ab49af858305ba2bb483c80d3046507762ef87b3040a1aac198412f80ce1bb49ff410580ce1bb428e93ff0e6a04143298707298a0c4418684ad2b6247f423c85fd0b15041637695a900ce1bb42b9851f0e920044214838111e24ffc39a8ca10a4214742b686530e0e0414027812f2b620c740f181dd20de0b24069808a825f0e0428087b30d560c141989427025d1ece26286ad26be428416e8c80820b041423d8ac509020774ad8474980ce1bb4ac247318a42041423d8ac50b921202376c55b00cd19b621092168cc33c7473b8197182110a6a44865308fe4df421480c48bef1084314845288eb0534007423384660b74b6f40b19d4a4b9c792406788ea05a425780b10cb6198423a81690022019c0628027026e12bc9e1447588ea17dc2b68567002219b43659387061608268208209242d19b623a865b0cc34824376904088eb17dc3a685730ada159c00880670a3e1404a9b80c523c200ac01394cf273e11d49c3887b061616cc8fd86612c1511d606380e323c254dca4487250cb61f646c384750cda0abcacf85b514591986ac38485194d17de2b6874d0ace019c008870707020e0c16a85f70cc234dc1b2873108921d22398c7070bf2180c39894a08cc31d3400883810ace560a2fbc74d00220e042b380672a6e560a23accc71ab6234c72143cf879e30dc0c48e3e80cf019c25785f6859729fc29c8a7680cf11d416580670ace4e1c2b6830b8c9a1b2c927955d10f616c4188830a8597196c28f857300ce0044942856704a211d49608d790cb64dbc2b6842b0ace553c0bf82ca88eb11d403380110e9a0e042b385f70d460e4c1a2910b128a556c5b645f7a786019a23ac0110e9a0e042b6825108ea24a478c4475abe6019a0e1c4bb0386163a185c30b060a161c4b642678f6634f40cb81951759019e383806702d204dc08b86cf2f990826a1385ac813302642fb81891759019e033856d2ded019e28f80110e0e196c2b685730e9a0e0c21582670e6a019c8fd90b3061a44ec104936105e6362a033c0110ace196c6bc82671f9e159cad4856d0ae600443a683830856159c568851d0cb6147c280955d194e019c7c28ac71576198c23a406780ce3c7478f8c111e2e36d426a89a484cf15b42b980110e9a0e0c2b3865b0a3e1c9413391fb287e44ecad4954f01be05fc1288d87085614043308dcc84cf00442b3865b1af2099a179c9b1090a26ba033ce9f1d3a2fbc74b80671b3d099e2b9851f00221d341c1856d0ace14742908ca1270e10ac32d85012a9e0bcc37687d9260e48b4097cd1904ce04bca2e8ee302162af2179cca1193210ac6c382f304ce30bc6908437164250b2708d07318ed34f660c81931a7937d61cd8e769a330c2c68c8abb1ced361e6c38ea09af356a41624cef855e269a1e5cad90cc633ba1e0cf2f07960f0269bc361070133eea1381b5065931ee383930302f925061ce8f4e925b063c7044553ab5225021aec39f1eb90bce1ae82f289270e7c1d08c2284870954121435d92f631ec7b842f3ac8e3b1a134c8871a1206245de40118ada0042128c16304d102662fb8cfa8023) (ReplayFast.packedGroup 6 0xe2c5244e5b8ec62192709c6492b3a11e26fec3872d5d227e8778711111e444480f889e95b70e241c58ada80f7185403d4c99993236b2140d1f3050137aebe795e306fd0a2e14590aa9b9b183c86d93b08513183c893427f84fe0a243054db58c1e51e49d84d8f8c6618c45564caf9dfa09c413a8cae9b17359c622818d1c951d263a48d40801f51ec0c38d9b192e003c70d4d87884247ca6c2c18d252d35eeb598ab49ae721f4465879c98a735cc0c98c5291ff2464b8988fe9af3046c9774b718d5e4cc2004c0f10011250e3198b7084531aac4a1401b8452006a462c15111891c0638096189aeb0564994496181d62582153c613054d10be308842e915b011c45644518a9e11426adc391226d34f61c5910c88af052422b4d218ab64df268ec6cf1e311bce37991fa99e305446784d198c924842688c75b2395028636380a08bb317640e54d0d8c6e56d267cc049287533be35992e899c700dc94145cd8c4e17323b5c0ed0ed5335e31893fa985f1b448b64b39967230bc5aa477f8efe3ef2635cc6b02fd2c86a4e8b20998f35b4728818d189d32f6119846312d92bb6231900080f301e45768f2c98d71c249574b939726066463549938126264a604c2731811327e0788c9e96432c848324cb5a0064dc47a34ca78d52097a5ffcd8d0332319221cc4391ffa318421a8fde95872ffc5614b199cfe3c3c7af839f1d1d2c5e369954496274ceca2694cb29121084b3e4b0f962e2c4c2a7854d161d2c4e58985511631328686790d7129117262e490a096972edc5a593a29897532cbb29488887310e4625843318ad10e621b84391fad30be0ca818716912fde30787fe976f2edc5fb818b032e2f9a5fbce0f03222ff255fc2ab055e2afa165ce9f1c82062c7d5412f859634540978d5685970b2c74e81871c7d2f565ea8bf71c1e063c6914bf7a66606546854bd59cc636140c38ed496972d5c5c4818b16952ede6308e6303123b525d5cb7703162d0a49bc93717f52b0e5db81971ad909a61348ac317562f540cc8cf8975706440c78baa96b32d645fb8d1c96b334340c9819518a92d3e5a98b4f0cc62d620e5c1cb272d2e8684b832e92db31dc5d0818d192520360c7896c882f5e1476c8c630312399a0e1c4b90af5060e8008df7201e3fc47f0845f101905e604b8182802300440e1912b02f212ec28f80110386498c32d84170b152b168fc817e882f105caaa492d925a247c0c8929688cb11947f3417982f200440e192630e0e30bc9d18ac4985f05e4650933b0022070c93192850a66147c280854312ca30ba650cca719410bd617a8e80994f5ef40bc4965a9525dac671481d87020dfc12c830687f335740ca8ea285e707142c840f781d603dc65c41cd885224b40c7929682f305e432d851f0022070c93183f882f300440e192630a3e05e432d851d227a259425b84f3270505e6008917302f20bcc4b2851f0022070c931865b039a1f64896936f096e150c06f927f0e8e0e048fb41cd8022070c0bc82f3039a05fc3a39222839b20740e64ca1838600442bd42f392ca00440e192630a3e196c17984170bbe12dc8959420985f2a345459409150d0bce0088179103a070c9318ac50a020bca4b2c011038605e42bd425181de03c479d41798ade147c0b680110386498c32d81a91eee03ec3ec891f085224b40cc80110386498c562928512ca09440bc4965a95210dc4f140a7814e3a8a0e6cca1039a10a4be39296903b30bc0e64585a37e259440e8d0e87ff16141bf417987fe37b462c8d7b1fd6400c0bc8cd899332f4c0c98cf69903183c30889ec98f707d40f78ee0957b47e41bf473f82da3dda232c46519ad082e7338d89031a318a0e1c6cf0386082c257873f0f6349dc0bf473f8416507c0e1420b957a082c2ad933a8417196c0e1851f0e7e2af43d8820b0d964bbc38393028f63147c39f81c3157a196c04b934d0fb21b2c63d473f8ac248242b481c3157a025ca4d873f2b2a00444968507039a10a4a5787b08e7f1c1c0e18abd0ab6320439f80971bd64d0a640c1c3157a025c06285210022070c28f949b22964e5c95081cb11160d3c3064abd957a147c0e187070cb615849bc844f1932082c2c18c809933482455e4c818d96536c63d4c6798ce3b7c0c98d8e957b2af40bf81c2985f247c0c98428957b0e4c2b085690ab600448a592410a020bcc10896368e93064c60f47439d0232a46d6800f1ce5076e7668c59032635ea0e1c1db03861cf425787070e91070e0e1851f0cb600448a583f9a412082e20b85df04164102165c12f031e380a0edc7430e7a147c61785610ad2156c0e180110a02148428e8abb239e4cec32d89bb137a26cc4d886af247e26dc1ea81db2b9a0b2c0808e6d2b61076e45b8cef055602f41fc89a90116076c2d647438ac2070c00883d50e852aee55e8abb1b12062c6874c2f83861584b7b4bdb830e3912590c62d0496182a3d9c14902a6371a04cc099239116562ca8f48861b073494b830d030e1eca576ce81073a3c42568c6310c6e290a561c88704d2062c0cb8ba8957b2aec0c381951ccd2aeea348e1292db06645ed4945831a30ea3a1cf1b12521d0a40ec19317d11ec66fe8dbb0cc637b22cacef50b2a3cda3bfc6631f951d2635682d30efd141e65a8cbc88eb3cec77f8f731bda3364185c0e908e90b2e080951e8423)))) (q (q (ReplayFast.packedGroup 6 0x3a12765cecb1a963a340c98c289d975b340ca8197175d38760c88bec9a9f38747004ae39a9e3c22570cae30a9a153c5704335866a0cbca1e8f06959b3b2c7a3498d931a2b32569c2a515a52b2eb2288a90ece0e2c60483a7226a0aac557833b15954c962a19364a62f1924a4491d91a5d18f62c0863d0fa54c1e29c940f159d4c1641b87672dea5bec2d982a129c90bae0c382ea806300c41f852a5aea24a92579c6af0d662bca1fad15107e94ba615282150475356e3698d5aa5cf187c22950bd87be207c42d846b2cce42f2971c2b9258f192cb5e5135871644d2567c86525ca4b445674af5a5ca4a6457a52bd8152064c9638262a55f200c24a52ab81e255aa94bd30520494a4e157928d842e56643e59283a222414c82c465d8c26085c0bb91bf0a6e1074057865ca49f15349d0523f8c3a1d6438e51c9893647248df523da79602a420c845286b705dc20e853708aa0d6a34dc63f083e153c0bb869a91731aec45c44558d161152903cea318760624722511b988a3f1c0cc8d66923f1924baf94cb123d4316207847a9a1b0aac3088d0c91a708641c388d2a1530ae4b1a508d8d5e1b6a181c6bf0a72153424d83028be31abc35d853905a217c494c49a183a24cb234dd7472e6a42a22e8c5d11bc91a6629c85f382ee59fc1c48041206242bc1aa44558d321a4c34d85f30a5d07168209257038a11524c1d6e3218a4b92420c6b72c8120f63f68dfc8d8314ec420465fa11a0fca2dbc2ab04f2446cb8d44d78736577a22dd68d27fa5d221edc5810dfa183c35785b50d725d2486c8897112a216c42588372bd2165c33295df0db607b41ed848908b6056c3b6884d0f8a086410d81d2890f223c80f9143112e212c42d86bd0b2e117cb53421d87be18ec36085810936152c20f8db5107e20f440f885b105611ac23389832092135c26c865f090e16dca7b89a10e021e1410e80ca9f2f1d9444c92e49b973e647cb84d11b95471629c889e8b63414c1c396072ce5078632881e10b6136d62a591c48be3223c88888950dfa126c29c85f09173126c0bb854b2392471222ac62d08a921e61578db48fbb0e1c45c445d8b6a1ae42c087030d620cec16896f510f248f4441849d093e1fa43ee835905d2087410d845c90f31ac443c45478a8e0de26d8c6b11b611f9e29c92070fcd0d561aa95c48fcf05dc29c87e70bce14b2908c6252421005624c801505d51f9e387888f222205dc29c852d0a5617d434e87e6824b04cc0924279870e09e2919c64f2add437635286f890e75bbc43990dca45b128c946521187aa54f2066c0eb019947eeab18334a3e73ea46eb84d11f650a4e3088292a39f14a40c58530a39716ccb1451c985a21ac42f9c7030be547160bb958aa37f126cb4351b1855641962da90d8a0ab1b149e44449818e419422284490c3e026c2264ea195863af2420d0551081390e357940725c90b5e72182d71d4146a67638e5703123152814c64b057254d25edcd5d17b63a8a3a1c2690e3223c2007c00f0e851a463488537205145e629b801ca1530e24854872c8bef151c2fb516d8eca22649d85073987641cc7d7514da95604049f8934ca26f4af4734512da3a61c649564b7387422dca895d35706fd0fe61fc8faea24f39147518bdb0316357425c8fae819f011c067510d85924fe2884cc1b03323d026c2c601123f181c23f477f8efe3cb2214c4291b0a247a881d703214254c2880d30f0c3a18ac16250ef99e235ac68f50db83de07e477a4fffa7f238b616d8e2c847f104411f93069c5b43ac1b845d5806e00d45d841cb83961dd22e9c5d50ba6022a710c09101262e9270ece21073e0e7470e4e219c420e8471643c18c92172cae9436da7360db411883c09e4f1b249ab4ea78816101c7ff4ced829e05546764b1fac9e2c7c75383a11e4d09fe13f8398a1af1ba43564e938bfe18143404df59d2637d474146e78dce0584a6950b7aeba3c8a859d69911013a7e7d58e9f032e30e2851c10922fd380e24d895c97df2fbc0c88e02a0ef16cc7af42f38c4e0bca839c1971d4541860a7815b1b3937060ab814b1b813fc62698d729fc358d48504fdf82b2052c6f74fd78d4612fa7e7c38d22993f2e32b93dc95b72b6c5594fc98b664c2a6d2c14d1b493eb69ba87ac95bb5cb456e4fa18d5e4aaa7b0c5ff05313d7e35b93ab0db93cae319966b0a613c965328a9514ea10bc5144f198c1e18cc8d84f178c723c3e30b91b09dff1fa43b1944a9dfb18543ff4eed8d461bd2771c5dd0de93b869aa96ea9c2f18848814e118bfa180c3414d2fa912031404d847e9a47363463281931db92cb65aa81891659342e7348c65031a3632648c0bb0781322e7088ca298db358c723818d188130261c591c52c892ff66858d2317fa06347074b9598da30241388275172930266048b9c98db31b40c68c9104e209d46454c91992209cc70b4c6d98da34bc1398c749dbf31f41398d309a173b7c6858189177d3b7e0c9818717cd0d764bd835d1d193b6e35b838905a25a7c812443185b610c41974ed98c8e54d276bc16f227110c60b7943f287a3c1c2184ed5ac6a42921aec97b06ba57f2765cfc907363e02077cecb1cfa03bc5fd4ecb81e603b460c4ec183b20caa752c04f00aa11ea74bc2c107053a3e798847e85770aec15e808a85830afc160808a9cff0e241c58a389ce7) (ReplayFast.packedGroup 6 0x4fec838885325120274956847b08a22a141818a82a7f7183c9d88897111e212c80f8949219e585c35f958d14a609b451f4839a3c6158c31985332576417441c93e995462a648bc8a7ea0bb05fc82e48398c1e152431993b1111e407c39696ed070a3ffc0b9883915214f8e3189670a0332a5c8708a8a979302bc5e44f0785ae35c44788f070cc640646e04f0791e235c416b8f070cc637024a6c1bb015e2532186c30d27bb2f6c4d28584a7a73904b01818918714f2e9728a7ca79343944db53ab94fa121454553a58d6e5ca29d0c6b70d7e2a5a9cdca81090a2a3a9bcc1d12e9d1b8e1c489ac820b1b8c3778411020a47f2999c9bd118e26b2997ca8d090a29fa8fac6330c7e27da80cc25723c13cae2a68f2a8cbf406432f47b3866e1eca858c637216132b63108cac84531a8c11450d18a6a43448918689083a1a548fa8528841319b410452d9880253622a9c6cf0aa533e62688cf88007002c00149a38e12268a4b8c41112e12d8e0758b6296070ff458140018332000291dc757265d42c61c390b0a3f710cc24b420d841a4c528d7ca9121e629d2816cd030e452eae12793e8888b0404222975e96a32eac5a84d8398be40b46c151058c8e2ec2877c1710ba52baeb0b8aea88e311c432494ad0d0519c633897169f9b101c7e645078a0e3b4a605c1891815436e16484c0a0c3316c9998e5c96b72d345ad818b17153bde86d8ef68ceb19bc33a949c801f003c1928dea994f1a946534f4d89924dca780cac92c2e2abc5178ef994b259445224ec3955e2ac45598a451d5b1adcbbe4cf797a6366c0c68cf68e371c6c8824ea1a3f60cba74dc0a502f91f0e299854914b22a7c55887c3156539de03f8c8ba59e34725c9cc8b1df22e4a113c0290046009c11391749c3f188432392d92af10ede74d949d076d32a60bb8a6c993b48ec65446778ce219dca6d4c8f991e32726b9cead1ace061c7254d1b81c25b2406f4bf997f2397467fcf011d9d2fd66b98f1c9763186c34141cf8052073a406c80d1762064467f4ac39d422b0c68d819917e9370673b8d35030e387a6d2cf8d1b8236947454e0b9d8629b25efcbdf14f92fe65fc8be3032e382a5fcc18b03222fe2761c177154103068f491ff018117c62f88aae9ae73d347ce45f1952a17c4558460d8c1a02145d045f194b229ac2f88a9e851f0a3c23b4cb38a7238fa138c2711965349e35b93d30dbd32a675c8d27195236b49258d731d8541761bf8bda8f671eccab94ff988c603ac21a956a9d233a4471b818918593f767ce846319893f667bf8d51033230b27e9cfaf187606646ae4e999c8a35740c78fae8327354c61981931d3106566a08e81032a3d1259dcb3b169a061c5ad4f8584ba527474d83bb006532be6578f2d1dea09dc65c4f398bfe46ba780c18918b533a66fb8f011efe3d141858ce08a0f39840c48c5e801f141c67482f5001e1bb2783c1011e0d3c4e25093789e0f1114abc4e79836e586a0b7c16f2b1d35162d297989a8707dc73c44439a8a066461143b788860eda610cd43184206647a74ef9832e06545c74eb380ba0602758cda7179a06246cb4ea9886a4562655c463091d124e2498c0e84e309c46554cc39df23c4c1398cc299e3056c0a98d548fb333c43ec4e9b849609743054e059f0a2aba6b6c4072f91041608296ea9ad73ce41cd8f709aaf13dc02a905c9897113c78d8c4b23ad33f6075846326252fbe61b8d571c7d0f3eab383cf0322063c5d743cf97b2066467e43cb87960f3c5f74c419d5206246204d179c0a063c68b4d038c5618a4a9b48c5880e0fec7f64465918a1192673cf0706b9334e66981950316340a669cd6d030e3942462c45f08c6334a3eccd6b21de053c6734405918a3f647fc84051fa508fe11f85a50fb1347e68f8ec508063ac268fc40708023aca462c4071fb90a6e462829b1a3d2d0e5a18e9a9f1b05648304d9f9d364e6c71e4ceb880e3e32111cceb1b3d02e61da94450bb2088c3ba80b900654e7e2a1875c9a3f3a2c0a981571a3d3f7620084091fb933462318cd09f9b0ff42018fcc9fb3100c2058fd89f1b100c7c65383a7063a6a68ad39f1a2a055474d539f82b205446aa4d719ae23a625a1d6491c792cae5a18b5103122caa675cceb03262f229cdc189186938ee6198e3b03123a62655c27519554e0e6aa819318693a0e7a78e83032a350a9bec4a12d2258829bcc05d097213e29b9c4070a19444e28991129c5738ac6a181871d05323e6398187191d4dc67d384d31ba532cea118cb2888b0404be584449aaf06346ab536f9aa238dc0c68c2ca6cf0e6c636535f9a6a30440c68e1ea6870594910422f86fe0e0cb04822f05c65032999c18d1af94cc619d86b718112c1e35b833b05a20e249f1937295ef2c1c9278af6a26b0ddc9f85021871644d48109640a05b063473042938c9a1b2c14943f5a50a0fd24b3c6b70d5e259a3e1c7c32059373e26784d51b9d3cae24d8f2a90e714dc4394fc588c20332400c8011f894cb66a68c2b03323dea884d1091a7d3c3606296c9018d39f625294ee9bff303c73a81971e192fae5f58dff032e062c5eb4dff9c4a062460c4beb9bfe39f40c88bea9c3b55fc70e819703162f6270ece1d1c013c26784932d032a062c67e532dab72352a784ce011d1a063c6894d339cea06546994f07832a2fca742cd45032a)) (q (ReplayFast.packedGroup 6 0x5d455785330eba15f42a4821f15662a548e285571511087e9909203161105d60348175137a26d4299821f0e0e26ec4d7843f07c2381c4d943e1916a22c43579679112e212c90188190643576419042938ab61564149421f8a661d742be854907c2087a21fc5490ab2480c4d943e18d5e59e444a8837112e216c4d78c81137e1b9c31990f121a212844d8854907d62d044db429393c65b0c4f2421f93d6434450d417580d205d455181750a662ad453f821f0e0e0a4c1f08e0715310f8624d83e12af646fc0b9958314dd0f86308883f0fa2212cad48a492c2258a451985b309e50a4e53f841d0a92156c2ac8a8d265e0a4c54c421f94fe10743088ab50eba2ae4591857d0c661adc2ab85490e4e2a3499788a5114221cc766881721da068c21f41758a66183c0ba821f154229dc3579679112e207c42d884b07c223e447a95a9148209e4b808a672b0a2a121f0ca770a92156c2ac8a850e5a2a44137968d0b660f5c43d8a9c86431abcb3c8895106e225c425860f0dfa18c42da9409132e335cac495df099a14140f78772843f14cc3ae857d0a92259a0d6c6332e4e4ec20bac533168a23242b1875d0e0e381c3579679111e444444b885b02ea29d40d6817302ee560c53041adad8629cc24d88bf0a561064b8283d71b0220620bac6af2cf2225c40b841d07c20c840b9817502ee06b4ac18819240629920d6c6af2cf2225441b88971096223c30786fd0c6216d4a04899719ae5764ac495df2732502c0ad804b03de06b410f9504864310743579679111e44441904d818d724f8a190d57b0a5a1a5424e88190d5e59e444a8837112e216ca048cd727c6577c0ad832091931abcb3c888f203e444444b88170c1e15f42a4966f1c12156c2ac8afb083a23246c0852c9c13152454091b5083a155c2968a8f090a360676681892bdd2d163078533168a158c3ae870714fa001c44791111b022a5c703c6cd222a2cdc8f14d81883a46fc45f95dd14d92d16307857d168a2d862ad8559152e2d1e8d18a8a968b152453e90d1156d2d062da86d52805030e08a80c2967f1a9478991e29653056c9b9467da5be28fa0cece07033a382221fc43f286614b2149d6c30cfa20fc1498aaa96472ae431993e892cf2a844b38aa4963b59dc9374b01956e2a049018a9a95f729f453a8a730d5e5c72464c55b0a924eac242920327110d0e08a92ec80d301a44dc834323c623240828ab091930d0c464857d0ea22aca464c7810d4612648f1856315661bd44648a9f0a9214cc5808529107e216c2d98a951512257682485c5154d0d0e4dc84b3068614cc4ae86c715f6158c759927715662a7c55885f314d52bee4ae86c70966465c8f381671bb636048b18b7a92bb12cc1a193f9156604145918b1d249e2bea082ca9f06062a52034c10509660d0c0344835a1e243444f143438e0e1b0c95a8ddb00c101a608284b30dae14cc4ae856321ae132442f8eb30d8e44541eb92770f622cdc30383492c0216cc1a18069291626b44df926707124c2c4db4343966e132403483430c6620d45518a670c1e4ec446388970d7a212c54e83eb0e5920d6303854f106a2a34537926707124c2c55548358c66181c30793b1112e216c42588710cce1f8c0bb8a6324ce29a23f1cb3f07422d021a1c6070c022a0453890bb2b6e11fc5a28b47299610d4594406985ca2e1c5ab8b7916ea01a40ac8301106a2d843f18342a1af1b9c259853327f2435c31993e90c1e0d2c346869524aa0e24532849b14cd435e54d8aa515722a0453891bf215e435a8daca9b154a2ae4540929521af183c00350bb82fe2a3c5408a71090a56dc5a34f07890a2d1a6edc1672492435a6c0c70924ee48824aec10512ba4aec364837f22d22dec8da495d820a12cc9fc468794aa4a045154105a3c6041434387510dcd007650789ed003a2812373c9b5135e26f44d989bf0a9a4342343d1e3020a1e0435186f50afa15242d98663990226d44d789bd1366469c868883f137e212c46495bb13610a0685580fd050110165528a81254a297a082c781020a1a1c3a886a70932478c36b8533122a2a945408919157210749d88897111e226c40b91110ece14bcb43817314e238b41c2895d080a4eb419b86e707460e943ec82b30562061c0c4867f2bde198c6c0495d8a664ec444b884b0b6651cc1c88a4a8d0f1a8c24c85330afa1bd42a485b30d0e2ae45518a7f119218444ae8a8d107e212cadd46878c1e4ec444b888f1096444434388c90e5a20e68a9895d14e51cb653b95bb15091a1e552895d150109fe96f8a4a820b1e048f185330c6620e42be810527d21e04353857d23c61b9c9d685b309320d2c13f81732a2641c41df809d2762223c888901f0e590d2e31993b1111e444480f82850d7e59a486682d78712299a142ca7514ca5a1c548427f9c5a4b7c1c293fa820b18cc8f193e90e4a1a9c8f18533020a4eb4b00834b0d0e05fc1bf8f0711e235c416b85f90c06198c6e0827f21760a1411446878a661aac24c93b1111e444480f86872c12556c0b99071077e0274396c72d14ea55ec548472d8c661afc870966d150a591423f865714811a1e31983850622433c39686bf12fe11449198a82820b18cc39286a30d561a9c8f185b30dde04143438331070a0744ba793fd0732406c5498a791bb62a729fec6ab0d0e16cc8f18391070a) (q (ReplayFast.packedGroup 6 0x166c0e88e93052d1b9e384878111d2582234ec6150d5e1adc92a90fd0bde2a74521905925be29a2283c4a10a6629f4550861525a210748798897111e2a2c80f86490aae0fac0618aa90b0218e435e90fd118e21341c28a6d04261e041b8419d964e027404d80690a662ae455b8aa515024b9430a841d112e226c3b3869d033a2a3c283876102e64cd438486e7074a0e143c0960906e2216410995c915591e0616a8b3e8ec34b9444c87ab0336049c8f14507a5ca225441b86150d5e2a9425081a50ec24cd438486e70f021a5c35a850724ee297a3b0d2e511361d9c44790532222225441b86af12d21a543b0839d0f031b743b9c5b32cc11d8648c891509920d5453887090dce1b7436f83a303f64f420ced2e511361d9c44a8837112e205c3578919122a2a94250865b08b219241f580c3155a1ae40ce93350e1213343b086e707561b7415085b30c361a02373c33b0dcd1d8630a81a303120694af7971525b5133635c833f0b761b720ced2e511321eac0ce86b925ca225441b86af1232245426481a50ec20e7436e84cd0dbd1d86972888f20a644441aa93ef14e11a7629992e5111e44443578a81154a13242a485630aae20e459e8a8f0d3a4cd43b08d1f1d9a3adc76984352f8230046d694cb09de492a3b0c7091502185428386e791d2297a283c33b19dd030e06180d286b703c48ac42f38262260c53e8aa1148e29b430a835a826329cc77e8a8a813b026c2998131013a0bca113c621044a268a04ec0690136027409882270a664a0428384050cde11f42a68a67129e2952283c533250219246569609070a141c33792df0cfb4e8433a854d15425df45204675a74228fc57992fa8a0f2a6c55c8ab714be1aec9728895260a226a23eca650be62a42202ca9b15722adc5528a8109361abc99a8968844f14cc8748df9044e50c458794d716221adc357951925f62b82113c17f044a37e4a898621044e1dcc8ba429d8e224bec4478a3f2d322902142ca9b15722a9424d840482630274034809b0a6604c4142847d07821cb4940829c88fb563429983c10a0e0a7623490190d5e260c14e42858c4205fc87494d7211218bc1e093a127d244945428983154104c6034809d0262158c04d828508fa158c29983c127421cb4940837f08d2580c9e9872b073a247ca1f8f5088fb192431085330e1232b411290892b1a0dc41b78427070a0f0423e8bfd2996269448f847b29ea50fc1eb94f10b421694198813927421cac451846910562a649138aa288fb0e1429984b30d5a1ad439588a121da11a453f8a991c062a8a234c8a10ec61da457a42858c92034c25286e6813b01a40988563013614cc04e817f070211a4179838102fe196c22c93171c7623c46cf94c908fa1cb4567888f22220a142a684d114562f2453b428594ca59fc142447d94e22a945408a35122a246474a928d055a4c9a234cfa71f3e580c7c98e4127a62de407a803b030e031406391e1262e3564015867501063c7ca648fb107da374c0fd8b031f3102760348131013614cc04e846908fa174e2e9866f9532153455145d3959e223c80f93a12c8a19f42a692df148111f655c8acf112e1f445408a352c2209fa234c069013604c404e847d0a660f0423488a10ec62b3c283ca8d0c7e4fa2234c469018a08c4aff838527421caa234c5630a6611a223ec0690262158c04e8533262e11a65fe93d307060c04643409d8e120272179d43108a22c3c58886af053b2a14ba18a8284832b3c4479111203e438c2348726813b186c04e866f0b15034ea8980d2813b544c30d953d29b60272098c09b00d215f42af864908fa18848f4953523360a740bf8621250249fc17985d306fe093c12088f1165604c48ba429d8abe1924a9a82bf23d2188422c865b0e1232b4112908908e2089cabc846d0f020dbc1b8824d180a2e7c9ee80590a0e12cca6493151f9a1ab47c68e91064a31ec3b887611bda0a7466c47819d361dce83886e687830f0455c47158c421c2411386492112089493f82f3049a3cc416489a30dcf0454261447d8afa152404d853308fa05fc1c086e70e2a1cb65518a99249e29ba38acacf1c8a2f6c9038ea31f2a3ea47d1888f29924784200901f1bae3c8cbe0839f11211646169833088fb01a423e85908dcf2ae42a483c08b2315f42af86490c36595c2c885dbaa7a0e0ca9045918c361644384931f038e45d487584c30602481a23ec57d02e6152404d853308fa2ae45518a7f153228cc9d0841d2d321ea49f492750f960e7cbaa447d82e6152429983c127422b3c4479111203e438c3959143071610f654e91c314810f065808aa4869b14b4433841d1609026e034875b06fa026c3638de522d212846ed9466813b4c7c0be409b80d21d6c2be837d0abe02740bf8c1306fe1b246f291690bb60d3421e92210f0223c435594cb018a026c1e0409d80d21d6c2be855f0c92425495d86c927f237948b484a3094a176c1a683f1087a0e0ca909083221a027423e44f3a2862a72266c5bb27a112364f7932113c90f860bb8354843f126c98341758d5e59e444a8837112e212c3079409132e335cac495df009607b42468b2880d305d45588175137205d454f806902ea2abc3578533043e1c1c53d86150e2a223c88883e1099a381c54a44cd883a22fc8df81732b0629aa1f0c5490ab2480454a421f80d2) (ReplayFast.packedGroup 6 0x19ba055c069096212f400c800f0a664bfc0554105815e474205cd64121fa166c55440aba4ee1ad4384857d07861d74055809d0ba62ff498b80c523c2494c11895ff0c3658d41c283152c1e1cac491862f1142249c72d93e8813b2a0455c8aa5013a28d430a8130815715f43ae92770d6a0b5438481732a6e02ac69b80b9285e43ec08293e90c722aaa082c173159e223c888901f0326591408281db08a21f2c80c8a83150a1abcb7341db8c92034c23d811b01aa076c709963b06560bec9c641db882a46548c0834721dd064e87184f2820b0a743578a4681732a0455c8aa51536107410f40ab82e64a2c0c99383255a5d6c203822309a245fc5488a751532044420e9306803301a425e800f0afa1d6c36b853309f605fc0ed801910be06040da837f11e2262c0a080b880330f0c00c817f036a0dfc5a180ab16462ac2055c1050c1e18cc1a5868d0d2a4fd4265847c80332acc540891512322ae45528a7125a2185499a841d112e223c9e288172222414c4b98441237e5a1c82c85550156127c24e821b0031076e1c088f11ae2176c5a18d15018a47840759329011a37044168b1b230e032c231826b04ea0e647c44131815e437c96d400f80d2076c120800f026211a42b190290a9214cc25e8399088a0f946b9862f0c920bcc56e44698482158c03481db001e04c41be8d11076f158c258843f0abd04c623685630a9214cc25e84b10dda16145ed8b3b088a04c44748549088a2cec39682d3285e20e41868104826309742a484710aae111c1db84690c5e1c9c09886b7238a2a82238d3a10be22c8c319912512cd11b62b184bd25764172007c24103b601a42b1958d097a12c42c293dd29962f6c38482db208e582487d94d1298a003a223d32f15610a169cd8ab28483076c2b1806904820a12222ca8115722a9455b86af266a2cf2120c24103b601a43848563097a12c497f855f088a1612120c1db00d209042b18285870212f45ed424183b6158c034809b0a6612f49ee82f525be585c76141db8ac601a425e84b102fe090414292ff0c42196c11295131bf2157c22c864923d2385c23891752ebe11b45cf81070236076c2598c9c850b05fc25885630fb24bfc0bf84b1097a05cc2a4855f07824e8482390fb0da60a14a659725088e24e4040807f233a55141a7825923ed0a162a48533014e0dcc14287c28fb3026c0bf424182fe01a425884bd0ac614cc12092ff2a6e544c2af80a706ca31ac87d947d2a6e076ca7980a708b2196c6fc85870b06242423891751206327408384b38fb23264629813b07f612cc3ce4241aa6e37e40b9854927f2029c1b1838318d61ad412094171072319c6bd8acf111e444480f978b21c6448c54f4241878250bc41c8c671af609043198639154d20e68ca902e850b2c8c142846922451e0632494e50c42471ca65858704c5111632494cb2cae11147f0893889f7026c03444b39022125221fc5570d8e479c8cb89032b8613ea04dc4b127f101a625989bd0966026c03487530afa26bc21f918d137510fe21f89b48b6318544ed8a0d25ca223c44585b1138912ce04d80690ea6191c38393eb02fe1e0470f86cf07ca481c259912a8f0305fc1c092070c8e1c1c22291048dcf291c5209203147d176e47894cb191d0f960bf8bdb27ba54d41c040c3936643844d8409b813626f437380690bb615f43ad809b10720f9437189bb135e14cc30a8fa10186522a1f2c7810a6626ec426948b135e030e250864907d6030c35785332416225441b889710b618544db83e50e1921364d786af0d6e18549058fa1112a223c1c2838b106e407c4d496e32286192c96f952d018627d241cc09b137d1b9e03485db0afa1d6c04d85330dce28744f68a0f140a4e9400e849b083a1534b7986410c7214a44fd89c714261d94453872b071226544ef46e780d2176c2be875b013614cc37387c7937e1a763d4869c8dcf15f43ad819d937e26ec357848d2416223c80f87a92dc6067437347a9936615344da419d8d5e18549058fa1111e0e2c80f89a9132a06722edc09b00d214cc8c685db0aae26f42a487a88e2b1c5437186b71f42178499947a9937e1c544c189b08bb714cc034809b231a15242ed8a1d13da283c50c8a05274a126c20e85290eca229c96b97410f8e0e244e38a131ab6277a2edc53300d2026c8c685490bb61a7634e86e313763e8430a848d891a279a38ac9eb141a43cc4fc46e793e627c490189e28bb701a404d8563231a157c37387090c3651f48de84710b661c542ed8c87236e186c324931f038e3cc488c89a90716422c4db46e78a921a7650d89ef1422480c503450793d628348d38a02833b450c4db409da5ca4b44585409b813a026c034819d0a0e2a8c55a86b70d3a2a34b85869b114629bc41b87090ee65bd4461469d894219242ab83eb01862aac3b9869d070a0e243738a6e8d3b128498583d70daa13d2283c069013602740ce8b270a66141c35b86af25ca4bec4479111203e414c34e87cb0f520e2441c91c527de299a41cd3ef14c51f2e53b91c514e51ea687e90cd0bde18fc5428a3d150e41643b0d1c314c51a7629992e5111e414c80f9111112a20dc44b885b0d6e1abc97d84a10c92155c1f580c307ca43f42cdc69d14f10f96250855707d619241c283890dce39fc53486390daa445427a940302820f5c1f285b30576)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0c5ed80a71f66025ca9b972501820902161c71b1d2e1a0c8de862f04821c9c1e040998a66067425590470da61ad425c809925822f6c05383152a3654da04cc2db0e160dcc0c982c3111e090480f83c12e820262161c649082a2ec407e8e2305850c2625c85410ac2106c385853302fe11b41cc87c716760c22236c51d0a4211a632582bb176104c62b0831c813b1c2c05581310139111e11593dd17b644dc2c282412996195c14c847b1a4a432469785a92b1a37aa184d3dd17b644dc79c8e110612385c120400f801e2a7a222c54d14a501ee52c8a4514d601ec53d443b952a153454f44278b961b146f2441b8a3e0c7220ac6491a490906a1883eb048110360ff833087d750c4228854d15050f96320838b12950ede310908886a72a14548904915390d363e98896869709e402388d2868f0e34b508693219d0c8683d91e4863f2b0456a431d8a860012182d5ed20390bce8af87e485bb4c0c83c429d855616d45b842939b96373c9b8424188a22a1210dc54f1519076e0bb8a6e81af2ab48e18a4a800b150400240b9a38626a2054c17714c5026e97293b1155d01a60a18d56803b2abcb718a888033223c80f889710b6581487e8893070a2682007caaf26422a52002c0050e0e01a425e84b1001e156436680a929a24452007c005001e14cc00c801d0136158c3a989bd116226b44dc88b504f256a44d4409b8afa26f429989b31376026c4f38f970525026e2ad809b0b6227ca04dc5492405007600280610e0e01a4258800f003a53148e6401d8ea24ad42d989b90afa1524331401980d212c4a028005801e01a4258801d000a006404d89bf137a14cc4dd86e30d5e02e44f386151f421c34a4583eb141102e635786e3135a02e4a4589af07d6185438689b6817359fc939409b8a6615242ab89bf0e2a26f200cc005003a003c299821b0d3a27b45078a051432277c2a6849b0712461482892d6800b007403484b1097a003c00c80b9030226fc4de8533099205fc3718005291626bc1f58615136e4bf487e40058dae026c1cc832329a20c4c9c98b6716ea2d5c5c38b830536001402581ef01ea4dca05cc5630aae0edc1be80d7017227b44fd81db142902e62b1837d0172279c50589f303b712145c240b98a9214cc05c89e9190220d206bc17f13de27844fe95b71e0e285a00cc01d001e14cc4df801913da283c50289df0a9a126c8c288430eca452445380d70afa1d6cb348a1481af283c2a686bf0ac64aec4e982d107121cbc1a9401980d2003c25e801d137e12c429981db0afa1d6c3d483c300321b5c0bf86e301360e64364865701ae10341da957107e1035e32b847b08f2035c30384271789026e7248fbb1aca3aac04d8fc083b7003c00e856303b6088e36491ea83b7158c4df92bb03b6276c4ff894f139d076e4d780b98a9243444dc409ba71645ec6ba401d80d212c40078533013613ec97f821b0172007432081da8173086c9d287a901722284395838b03b5086e055809c83b74b7c4d44131a74a04c405c88a1224500660ed89e7141627fc4f980192dd9076e8fa81db0bce183ca9c8a0083b743c441a89f68263282c5578a152642280204dc17300d212c4007853301364bfc055809d026222848a190470da626da098c09d21da02e41a68a0e81731d8c8768507091a1abc90540ab8f5226fa04eca07143a27bc50892031435003e03484b1097a003c04e85590d9a36a488a831f01534e1c2ae937c813b01a425884bd001e1c1c29980a90afa1d4c3a8809d02fe1b3c9e186ad06fe0b7c16e88f11ae22d0c2ed94cb008e02ac92980b9270e17c4223860f2756064c44b88171096106c098848508c62bec53b4131950e29cc1908a8281731c1c36786ad278656a439c94c5063a38ac98885f1088e4eac572833b0db2576c5b840ab8ca63a3a054c00f0ac601a425884bd013a4f0c82e409d80d212c4a02800e81331b9c51d4019a16a25ca007c019001e01a429984bd096202ac2be809d01322ae453780a90daa13d488a83d7081a05043ae82c107123b54b1a864915563f24a7240a98e5a2ae204cc09d02fe15f41e1875d0326225c447881710b6444480f90530262026405486b70daa13d488a83d7081a05041608ed52c6a1924a7280b90b6621c4bdf40a994da17cc550409982fe2a045528a710c2a4b6c99a90592b9e0d54054821314960e1447886d50572192c14b837f222a4d5c04c83170fc504c60c9888f203e444420293a1026211f48709321150a5914520822105723f843c0413194fa29b455091bf152d02761e1809d154629fc5198a6f015e186410b92db2506205204ec17f0afa0f0c04e875d070223c45a19317018a031c8f08ed5004e01fc0989693213613d2098c14508fa372c2679370815701a425884bd0032003c29980ab0afa1d740988ab903b64bfc9f441db8c8218e452490a9155504c62be875d02624bfc0c9888f203e444444a8837112e216c40b865b044a1c241e1904721f61b4c35a88ff0446076c10d92df05725464874878129ad088e5408915154a2adc54d8a5f155a185421d92db2dd2409428196f50b7603c42828770843f192cb55421b8cea4c84b228a4083b729f452d8aa123822a5a0c9d2d1279504c616a927106e649dc18a8304815701a425884bd0032003c1e18533015602741c182db25fe40d4b6592ad0cfa) (ReplayFast.packedGroup 6 0xe8c33483a703ea10240ab876a802b3b6c28082d10d3e1f7c358833b002a17aa215c5b30b6a5cba202c6af0d6e1faa1f5c31d0aed0f063f48763104e37f2186c2f700b90b0e13981d31042263a0ecc7190ada00120cec9d713d6272c76d89ee824310ec55940d38d7e46ec2a6849b215902de0bb91de816b4814289874d016a150c05b81730156147c18693d90a02034c93689bf137604844518837204a26aa090d66f1371034e0b9830d0a020b0c4dc80d30dc6433c45188370242277481289c906f20762090c9bb033a40944d383791355034eadb89e0816f02d43a685730ace4f642a1851f0a261404055812102fe383c72082c3016e26e44df8379061a1b8c86788a10fd2034c4ee81d983b22702069c7fd134d02de72c8e630e1614041bd80b701a50b0e5058a11141a0b0c4ed40b7846a03d4216853f10921df405b8be70613096482041218a02144c28f854327b21d3405a83090c52486493e812113710c5619d8d26824302ac18683150242284218ac63313621c9c451883707824094506831514050f064e789cd062b107c7954309926602ac4da80d3861a0c2450b8a01155e034c4e8430da74a281c35d8a1a861304843198727114620dc184841d1e56280c81289cc8243281c50d89d50936048481292310a610c264e5902513d50b0e3198edb0712273c3f2837926b622944e187d11096184c1578217050b25f40dd929083b30abc309870524da2764b3488a51096188c49895890b6629a42c584ad285d067615786130c660e24a3f8217085e32843fb8869267216f41d183a70cd2107c1a087b48243106420e921713dd034e8599024816b02d43a68aa50a264f64090843b0a3e02d4550812101a61d342b985670a86144c28086330482067452a8edb0d620cec5338d272db20e2c51595410879067653b837914560abc2178a6724da0dd493e8f21206a54dc33085f9220253b2090c0b50a3e2a8428f85132742034c05a85730ace4f642a18121153e1404b3788a511461f4441b90250339048638284ad097644b45ea8d03205a0484a9b934d0d5a09640408b16833b29dc343894d2c4d034e05a874d27b2147c2898501243209045428aa515422a7cb7193a1114a228c425883707aa482481285b312621a1a05ac74d0ae6159c9ec85430e0a1474290851f0a260c2406980b50c5248649f883eb176e2f545a584bb1e3602fc0ce8ab3156e0c341bc926d146a4cd41578e26833b144c28f85210a3a150c9ec85670ae61d3418480d3016a18a490c83eb17aa12ec226909308322d2c21682c3155e0c34927926d14d502d628080b50a9a2edc5ea82cb097606741809626833b3c34b6c819d149e2bdc76d8a60833b15348bc85370c664cfc73140b58e0a2acc5408ab70a6e1aec1428241016a1d0c1e591a90976532412f8eb109aa311c0ce8137005e1b4c1f8419d86f249b451a865d14e102d65408537083a1c149d1847b29da067493680b5266a1154538419d833a5b6499a81d8850b2a0429b8bb705962d2c7318ffd0e2e4cd4142927d2db2067423d430d8a26147c2a193d90ace15cc3a6830901a61aec24d87050a3a1484280842d0c5248649f883eb17aa12ec653813711c6113401792f108320c345478a5f11724094538888311120dc48768767070a473c819430d8d761404161801d252e2962161c5730ace18cc795953903163b246528ebf1d5e3f12069c74d0ae6159c2a1851f0a2605fcb6c80d3229a340c8169537101649f49449219287e0fac58c40d38a26147c2a185670ae61d3418481730936148428080d3058609042a6921915022adc52f957b0d7648c481240d3a36605fc93e83750bf210ac08a80d307d63a7a184c54306120c340bf885329865b6426283d52a6d0c36184874d0ae6159c2a185210a262a6c1868a8307d61a6c5ea82cb14ca12ec38b8314861b1c149d1874d0a262a6c28f8a970ace4f642a18501243211ec1e096d924da0672184c74d0ae6159c9ec85430a42147c2898501061a0c243a183cb09761c5c2278a9715360c541e0ca651e4a3b6c1bc8a52862b5b649368137005a54f2186d1d30976113c21c8a7486131d349ec85430a42147c2898a97152a05fc12096d9243228a453a82af015e14dc61b8c1906ea44e4529833b18510b0e5db908123a5076654d8a7114be2adc8e48a80833b34bc786864f220502d61bc927d1a5e28d45388a810c5e02d20c9c165251d03560bb8cb2813b03ac23088ca80f7134c2688f6c801f003c18e856127020e148fc888b0d9e1584b9d80110a66150425593c300f5003e2a0800e8133292c1558ab2801f026418e856108361c2c299809d097212ac28e80d51a4644dc5c6934d2e4a025c4ad80810da6177c1e08cb5001d035604c831d0e1612ac25c8533083602742b085010136223c80f80d5032610ec0ce90470d6a1b4cb228a432812291a0c9c09b112e212c3858405208e1b4c559978b28e6292a06ac5330836026404e809b112a20dc120831d0e16147425584b90a42158432b81930876067422391c3072208aca468d2501aa022c0ec8ec10a1655820cec17f20ba2f6c2c28b3b061a0b4c40e942f2f11064e38584ab0a02101482391c30d6a5e2c8468ab68133026418e40c1a99e3e6a04cc56108361c2c29985210a8212e4255851d0612411c35a8469033a02640c9888f203e)) (q (ReplayFast.packedGroup 6 0x1df428080c71e8a00046dd8f3b0afe101c21b815f0a122b7c26495ea818f031c79f8513018e3cfc2b78f3b000236ec25c8d41291a0bd474080f52f8e38a2063c0011b7601445b78501063a15940b084c9166e00046dd97bb1c523cec2038f4716de35041e48c1f01fe4e8c02c8cb901ee118c98980cd0f0a10b40fb80c6879300046dd97bb1c523cec0c682ff9e8e0bfc65c8463136245cc05542ff9fea02aa128c1550a1105860008dbb00a2140418e8f3b080e15947a38b6f02c24e8c65c80f708c635e47148093230e1e1441897ad0a12056c78841f79a825eb401b81551e223c8c12c94970edd05860008dbb00a2140418e815f273a00046dd80510a020c7460f85651e8e3cec65c8463002e53546a08155080e02260b08784802f00042f88dba80033cec0448f3f080e07dc65c800109ca0c7402a8f3709a6005c8bf40898112000425c84e483ef013c044800109ca12e418e408980023a0407a814b1a8202243a481f19f5a069a044cd4100023a0407a80891e7e53e4714800109ca15847a381f109aa3cdc20784c91d022dbc791817f06ca0d84796839d03ee4d34a9b83731e22147ca1f41f7889643a497841f1800213942b08f4716de21f43ce87a10f0e1fd479193a31972118c4b0855507164a2479640899a82000474080f509ca2dbc280840727460c7465c805508ad000679d80011c52043c04485650ade3d1c79f81cb89a25eda044c0011e8a0f2479f8575039635040448f3b080e5f0471440b3832202ca0b0c8310a11022679d8e290992134c79b8089183e09440c88091086e02cc3bb8b1b03ee4b64799408989a63cdc26481651c5203fc9c28cb901ee02242168433018e0584799408989a63cdc2648407029e059402480cd08b2494c79980891d6a3d246a18ee7090207f40f88f111dea0bfcb1844818092053c01d840710110eee01583bb1ba9022604481e907da0eb492143c9839635040b28f45000238a40878f3b0ad23d1c29284e320ce307a0e7d3a31971072e0008e291e8a063c0a4810f1e7604ac3c6879316361df40e58f3f0aea101ca3a84c909a63cdc0fb8f3308662b7c60f80ff270a03dc0e783c883ef516c9298cb901ee143a0e5c149000238a4087818f02561e54414878d0f463cec0b685691e8e1494a32853d09c6264c26484d5085a10cc60f8cb91e6e4bac79980ff02c31dd42e481ca800312047a28f3b03ee32e40008f330a2e350425d84b51e7e0584a618c1f086e2d8c87d8f368a2f12047a28f3b03ee32e40a481090cc512060008f331e7615942b784bd1e8e3cfc6a084d1080e428a0fbcf3b16de03ec9d18ef3183e1164a1b82511a82052408481f71e6e0fec28b84811e89145e21b819909221e4409544819e7607dc79b83fb01f650dc6a081090aca15bc7a38f3f09aa45fa0fbd23901f650dc6a0810902922dbc9d18c1f04a23bcc30c80011e663cec024847308de3d1c240856f02fe3cfc4cf84d126e6160c2c48f4903ee3b9a240c2511e763d142ba969d033205b4240812b03d217243c9912f08123d22000c5f31a8204240a48f3b0bd62dbc33a862f2746307c12880011e8a15942b78f470a2e3cfa317cf3b0be635040a481090cea17ac20080f70c5d19d622c8ef31972118c7a385651e8a198e32e8c1f039e419a32ec19926a24d222f9cf3b0bd60f0c08a85f31e8e15942b484bf1e7e493425192ed197203dc5b18f370cba1164bcb83ec8cbb1004317c491100a20922f9cf3b0bd610041a18cb901ee118ca5f45eb885a10d42cad4e3183d1396740804b1d0205e479d80f528ed138e1288191012210dc99e80b2832f14940c880910f4d05863d896d480f3134cbe0404b9c52003603c8161009605e45b78197001a350425794c4801b01e40bc804b02c2065c1898dbb0bb600343c787af09b75ea479d4197935642dca4f8d41032e523497a8dba832f2dbc26493411b76062e26d84e526ad05860d0857e80970b9403c8179031636ec025948d0de6138c18b859529fa26da025c079031636ec0b0907f1a82054401b8f3f2eb6132449d8317069e52cc77a81e91e92012c2f996ac831701e483f8d4102f20f4203cc5eb00f105e60d081951e8a062c7148f23293e065c60f807906c205e203cc1a100f118665b780352746307a2f9c0f51e7517c65b78b368bd7068494491f68bb72dbc0ac81570296054479f8f111b7652ec6a041cf9e7602140af816d02ca05ac0a380ff039d115e79b94b91fe1073e79f8d41080e03dc7888dbb06663b9c0e793750f19073e22b82e51e4641b412c81ce8667042419982e729b90f260a4810922ce04ac0f487930eea201c1e48f328a2f13448ac414182821b5428b84f880f701ec78545d38e8209022d8ca6902ee26da187c30f09f116a630f84210c9247fca4e82612849166e038806f03510016002857e8b0b1b246f2457d82022eaa18cc437063115e632b8651214915762ac85068a7f156c2bd45318a320042283c31d0af1007e2ac801e89f74774a6944cb925e0d041d244b3a4f25bd2258c5650ac20012255c61724c2544411d449f870e46b221cc42f08711276829901f0a9e5452246c219117a1a2c3478981107911f630982af050b1f44425828488e31844add446d8b86467ca13938c88d318c48324455855e2892223c70911d110e63198613042e218c15787fd12fa) (q (ReplayFast.packedGroup 6 0x414c1f0404fab0a194c155827b20ca1d445364025ab522a3451e804f150e00943a88a8a809f56a451e86cf270e19341c987dd14c5009631b91b08047008c012807100de06a402785430aed013e05a8023809e0154012847b00e201bc03980750b36008c4768913296e0254bc088fa8047008c029805111e5014e0278055004a11ec47640518b36008c0089767004a01540278913120202541ef846500a23fa4242854111c9014602a804f0b2213442f740258046014c45b807100de01cc03a8025120a22ac47994b72ece17c42ed40258046014c45b890511e618cc01288ed11f645e490c88e4804b008c39297c48047014c02a802500460144482851309ee17440be801c8bb7240447688fb043a176c47045d19226183c038806f00e601d42ac8557296e23ec476809521e1166e029890487b718d41ed4561a1ba1ab2029c59b2366014a04ac561116d014e04a8555009e014c8d2867d0cc622dc038806f00e601d4a5b88d712163ab42b0c53911f5155636485d0812b198c38585550cea02522aac561012b155433e866300e201bc0398075296e2404470890b0c721abc34388d70be60254b2e88ce8d0f22dc1c6821912de23ea2b0c8b700e200942b0813711e24eeca22467da5365d9c45b8055004a008c2ac855b0ea605f42ed890111e623b447088fb07be05dc72a46758ac20dfa331d3d91225194620387708c5f402cbb08ff28c331adc8ae45f384420ae432591ee8bb71b3c1c985da8be3156c75245ef99a23f9210ac2150c7917ae0df87b703d51796230932a8bb70b6c8bb45c9855632822cac5b328e5164602a804f00a237842318c828ac3014c02886c9069216422aac05500a61914988453d8c7e3c3a232c4652ed9148e1628ac90001145e5698ae889fb36dc7a084d11e7912ce259948284f70aac13d449f884213f213dc60f0e0618dc10c838704f61c3c345868f093e37f406495a70fd909ee10c86370e06225c44787d720a609ecb0380c92b4d143e308863c89fb18b430544eb9c0a10e2272c6112dea4f7cadd44e3a50a4dfc37a44db8aca04c225ac613042e48f4431449d886a4aaa240c4f709425a5c92642dd8cb635a406bcab7156628d4157861314be0cec35880d7243648649048a9b151e16cc35d863527c1035e55989bf146a2a040578a5f0d620cec31182af0c261c1405a85430e465b441bd82dd0376432c2d980d7047a17bc9f086bb27de2a6a06bc6b106761f3c3ea883710ea577c15380d685bb26fc05786b106760abc48d82390f9e1f443ea87df106e1fec43a82ef2bbe0eacb778127110e2ab4547937b2a260d9416e42eb911626a20e7c389154223e454f86b7219e229445188a111521f4442587df0fd21d9c0e78a2b06f21b8452a83a505a21ac4175922488af05dc34d8a8b15121adc31993ed2072085c5288379144d10fe82983510e4a26d4371849d2a2a43f44d880ab221e26da05dc4e104bd007600e93f10a8602d4916843f09421c149f788e9090202ec1bd443fa45a18a4250870508a61094240401d8a92150c91f8559087e115c25a8a9f016a49341e1855715662a2453d801d0d36229453588172db2041451744b58a864d6c902856b016a1c14bc7843f08ae2cdc2ac8557094212d43688bdd0d5a427cbda82f724564fbcbb1837b09b6387437084e30a6e46a424293ab06762942271ca8114c21a6c53944db8e0a3e1412c859d219512d62a187052f1e2cdc05a924d0aae12848528f1488af150c05a924d07aa115a240c6d52f6a460a22bc43f08ae150c23ed23f137110fe2a180b5249a12843828757087d115e2ac85570a9226fc250978f137659bc452881f016a1c1459b89af13621b54958826e889726ec19d89aa808752740214439858a00021e4ceb312750ca610a847c85ff148c2f242f5a4c647549be422d8d6e00520fbc4631991073e31983890872439a0cac6d5228a079480d8651277a08b41f48c2f22d6050c73d417989d613f20b0c2590602509a07bc8b30255031e20393948097101c0ad876c8063134409f401785ee1ab2006c4111a8a169401840018096000479f8155002e3502000c04b001a3a040ab8f11000236ec0a88d4116de52ea006c56901ee144c00680c71e8a38a47a38525000236eca6493811a822a940c787a881ef012c0008dbb0a2653246a0815306263c42006c0f71d02012c0008dbb16de2d746a081551e7e144c00640f78bb6012a006c0011b76031cbdd800d1d01012e06381611d02012c06381611d0203dc79f8f45000236ec79d857b0632137c60f817908b2058c0a2933b005e533ca5c4179818e058474081791e8a3cecbd487ad16360c6460f80f516de4c4c0e7416181ee3cfc28980f71e7e15a479d80011b76031c7a297bb1c5205846a0818f05fd058600094c91b7503de0008dbb16de03dc59b8d4081ef031c2808575000236ec07b8b6f120503de0638f450a0200046dd816129d238a40ca97bb05ea155c0fb8f3b1de603da17ac0c70ae907de0008dbb2f7613240af811b018e3d140ea85571e763bcca5c9159085a10dc2ca4195818e14042bf4161824e031c3c787af02c23a040ca84da82c307dc0008dbb02c2307c3ca88130f2600dc5b78f3b080e1424264941105ea01648978ef706460ca485342f596de4e8a0fbc161183e2dbc79d93a301ed05863ca88130f26) (ReplayFast.packedGroup 6 0x544de80f3111e407c03889bf018626a4b22897f05b60b2412b8253049e0dbcaba908729150b2603889bf002a26f406189a901e6223c80f838b108226ecb22897f013e0b2432285cb29c90b2603889bf002a26f4079888f203e591435f89b3112e212c4dc9473037316cc962948a81871c249d18015137a03cc447901f00e226fc16d8391206a4b7c12c8253012e06e495c80c30592412a04fc015137a03cc4479053203e01c44df809f2a2a26b204fc015137a01c44df80f3111e407c04f92c31351027e00a89bd00e226fc079888f203e450c04f4315a6d226da00ac543130e11f403889bf13761adc18a89ab0d6200544d386330c264d6c1bd965108960abc4d493e10b6a027e8e189b6802b18ac2a1809f13764d9403889bf0d6e0c544d58377135a1b8c00a4315862a46ac4d344dba59a2cdc84c4315a7b208d418a89af00e226fc4dc842f135a0dd449990570947158c2b8856d07d50c564d386290a8a4f344dc8071137e49f44d684b5085e26ba079c0f3135e18543898535136908264dd8953136503ce03889bf01e6269c93092192412486c10489b10b664f244d940f389b61c24251853300e226fc112919d13561acc9b6870f137217849dd94cd1376112c0798385071626a415c915726761732079c071137e1adc35988b1116a0c54a9283a5219a0e8c0ac80f311460a8441b96350dba26dc2dc85bb2885136e03889bf135a1b8cb3f84db134e410c4d586b326d64db416889b90bc64eec35b89ba89b701c44df853d243226c2251c865134e410c94c89aa87cf1b1c34a919684131abc93289ba80e31a1c4de8071134e185c17587530ea226e44dd9481055e1abc44b884b2b1226dc36583e708964f041c295ad270e26c42b18559217208244d743e78d0e26f403889a70c2e0bac3a989b9055e1d444dd9481112e212cac489b70c9a1b2c38384db135a1f744d488e92786406c16983972b52261425183e7003d136e34389bd00e2269c30b82eb0ea626e415787511376520444b884b2b1226dc365888f2222216493b89b309ee26d41c988192bfe56b40b9958b136101c603895e705d6136c3a889ba89b701c434389bd13561acc2718895106e0cec17584db0d2e5bd42d986cf0726542c3a995ad1372577c17a89b704b621ec9f7962c89c70bac34389bd2e92138a26dc9ab06761a1c4de86b300e20bac44b889510961f7c41b82e90376136c271c7531371136e34389bd2bbe26dc17a947301710bd62d9939680e31a1c4de82f513521b3c03889ab0d66088432a82eb2b520e5c2a4855913661d4c2ad89b9136a26c430786352e92107c44b884b217a45144db407189b626bc383865526ee109416986ad2a6601c226dc70705a61ab424c89b50d0e26f429a92d1111e4444b0f9184896701cc9bb42f5935a26d41758687137a22c445a87530ea226e44dd8279055618dc29a90d9277226ba175c2f50ab60bac4dc869313661a744dd86bb09b6138c2d989b10d0e26f44459413135226b425989ab136a123430b9043134d0bae34389bd0d3a26ec357860f05d64fcc43542eb8d0e26f427185b305d51a7634984e30b661a1c4de84db277626e44d889b30d3a0baea3982ea8d3b16cc43690c1209217144db468b8556000226dc2f5135e136c34546958942479c6ed893a89b70bd44d884e30b66152426d89bb136a1a1c4de8615234e20fc42594412b7626e2271c9b1241226bc34989b309c6136e34389bd0d5e136a349c55905e91a2e2ac89b289c74ad44dd44dbad7e26d217ad263136e136c17a89b30d161b0c87b84e3223a26c2345c2f51366136c93189b70d2626e434a89b107be1a2c7f990a12cc11a5634389bd0e0e1a4c4dc94b5135e26ec17a89b309b6480c4da46938d0e26f44dd86af05ea26cc26d9263136e16d4809868b243233d44da468b936626dc4d8937f2239136e26d89b305eb1b3438391150a262cdc17a44db936a152c26d46878c464ed226dd1731361008e01184da832b008c0ca4131804604c2283c0230a0d00160118004838b008c0e243eb80460faa258c02309611576011855c83b3008c0ec400f8046003a18ec0230639106e011841a844f008c113467d8046436a33ac0231f0908be011822e8cc7008c886436d80460db2321c0231c5917ce0118ffe8be3008c64845ef80463b8a15dc02305750b0601182c08bbb008c32145db804632b2094c0230251006e011801a8ba3008c2ee459b804645d22c8c02322d5142e011850a8a1f008ca4344f7804643aa1dfc02321050e3e011913086ab008c83c42c98046413a13dc023077d0326011902a812b008c7b4408b804621ba03ac0231e6101ce0118f2e80e3008c1644033804600ca037c02301150156b178ece80a7008c875927680a31f6c1c7404f82ee183c29c8007111e44448298354804b1b3cad480252b0a52141c2804f149228e43078050809f013c2c980252b0a014c537860f0ea229b4a40968b111e299c53291110a72206424d92191639014e3679485070a194c02980550fda573c551405584321f5c686892511a5014e36786530fb9013e01295850ca656a40278a43155609ec534404fab522b4401295850ca6013c5378a4904322a8cae787ed0fae234c06491d70a1e29fa027c0252b0a1b3ca4283852b52183c0278a3900a31d4452394812432223c52082112222)))) (q (q (ReplayFast.packedGroup 6 0x3d4c0fa852e8b733a8c01b815928863d4c0f78efb064616464b18f8a8a5f14bc77744df89be11722b6cb7b166e15b22c7c1f51ea515b65ed8d79014d158e2038fa28a8f03d47d1452f9ea607f42c38fb487df013402c945b1f35081622c84611de633220f3c3171df506c60d8820503ce1aaca13841112e20ef41f784a900ea3f2a293cc9f269d13fe366911489c72cdcbe684f889574d14b1e4355aaa639f41aa4489880e1344bdc447da5c23ddc22ec31d0afd116e99a8b4c863f5bd491b902684770e6c11d410d821a042c29741d383a61f1445743158aae5a220b0ce35032230aa06bd26d0e0a035c9a186a5002a2bba06bc315077e00569ec926d2db24fbc96f843b02c206844c380d72742005418f8a312042291a18fcf0103424e845658a41148a287c51b8a3f0c66184c358833b22f24f849dc8a3a82c34b7c9ec96d915d60c7c314977124da5b649ec92df058a005456c8beb2856017418f82db262a02d482083d502c23f5c198443b8726117218fc01527b25b6496f82c527de49b421d831f0e9a4b2221dd6d117d50c7e5649617063e263421d8a2f08b62912237c4a505c61ab222ec6432809116e320869088970b6c96f83912386544caa8808521ea51ac195924706591116210899e887f111452a442b8d5e500493044258cb60abc21c433982fe00720e7c4a129a206020cec5452db210b40ce81cf02fe0fa2184c05d2229073e0e780b507d5095e158876e839f4fc41bb91ab002a05fc0d085452a1e10b41848633033a0ce40e784250d624cc419d8b0714c6095c51c44258cb6115c52641cf8cb6073c533433994b62a8421281a119525c8c73485731cb20ce472f4425871229b219cc4072e3e228445487e90ece5a8c4ac895515f20e941d3841f091207e419c8f2b25a90c261849135084a44d48d5826b2a1e4cd448a8aa5156e297c538845d155910968d5950f14962adc52f950d14e10fa600e855e86130c2489a8a7086130c242a38a5e8613067417295b706a205fc2a286d307d202d4184928f09420074bca43098482157c18443e9833a1b4c38287e12036211c1f484250b225052184c35107325874724419d861206721b7d38f1a02345a184d3f1061217da15bc657056d0d1e0b5907d1eee03eca239684862b02d491742ff949e29f45308755147506760ce91ab149d06760ce837726490676540819d0c565dc453e419d8dae0b9417f89d7033a2c1c1c4850103420c7411642ff8d6e18cc530903902ee29da17ac55709e90ba603a967c85930b4ca6494df29a5095e2a7842b1ebd093e28c83ea8413003c2bf41b9842e12aa079c6af08b50376ad4856b111502e6359861524a9027e7e3839b1efd01c635b86af211a220c440931d0fd21d8c80f90310a4a1caa00cc015137a03cc03889bf017226e40dc89a9013e269c42289ad05b61c2400c89b70da608242d980c3112e1f4406e81bb0d5a12b42c741b9841216cc0dc420980e226fc00a89bd01e6225c42580b91372027c49889a6818701c44df80b9137218cc00a89bd013e269c07988971096552c0618019136e00544de8071137e02e44dc809f134e06e44d4960113561acc82a833707164f020dcc0190629030e00a89bd00e226fc05c89b901e6223c80f89bb2cde1ea403889bf017226e400a89bd01e6223c80f89bb0fca0e14b378019136e18cc04f89a70c2e225c42580c3032a26a2061c019136e00544de8071017226e404f89a701e6225c42581b9054d006603889bf002a26f405c89b901e6223c80f90fd070a18cc04f89a7112e212c1c586e3055e24c44d48709206a41942d983831376006484c86f70a2a0bfa05cc015137a03cc447901f00e226fc05c89a90c82030c4db86bd07164332061c0b9135200544de80f3111e407c03889bf0186172cb2589ba818701c44df80b91352190404f89a7002a26f407988970fae58fc0e8838b233102e605c89b700e2030ca45968b0155030e05c89b7002a26f4079888f203e01c44df80c313625b8c21389ba818726d405c89b701865a2c4d940c3802a26f4079888f203e444403889bf0d7e469c4d784210e565c4437140b9802a01c44df8639137a03cc447901f0d7a433437192df22861524325948b0156077409192fe813f027c4d480b9135a00544de80f3111e407c038843f137d027e05c89ad013e00544de80f3111e414c80f889700e226fc1c680c31372183c1a396410d2e3f3c29389b4818701c44df8015137a03cc447901f017226b41c688411376414c43f892b135502e605c80c3044a027c2a48071041226e4310965b04c60dcc12789a92f0e0e4496f864b2232522c055955b03ba11bc13d86d5028613fa127c015137a26ac35981bb01e6223c80f88950fbe01c44df838b2c8a210434b86bf12fe26ec17489b3066e145482a420985b602e43848015137a03cc447901f00e226fc127894713520e2cb2288410d7e0822127c225013e00544de80f3111e407c44a883700e226fc4db897f21fa59141c289a924e226ac3598627049e26ec22595de849f0b6c38486c90d5a556c1b8807104f6267ca4540b9802a26f4079888f203e225c4258071137e0a8405c89b70d7a18e487e9645070a26a4a8d82b9049a26e430782f50ccd02e605c8709002a26f4079888f203e01c44df838b2c8a210435f82db0411030e1128709013e) (ReplayFast.packedGroup 6 0x2dec0118e991fa603fca718c4312d618b41248001206e421c0fc830b24a619fc77d83bb1e364214b2c40c3809a04c41fc40c1814e004c05991f300d6013401197ad1fa502ce05680a71f52004c6eb804d21463572056c0a70ac63ea2035c06b0026375c02692f31ab901ae0538fa90026375c0268d5d0212012403594931f4501ae0098dd7009a3574084814902561e5440987931022029c7d484d31f3647cc2648b7b00d6144436b80c31d4602b47a9965903f207bc2088f231df6423c006823f04fa19c2056c06b03d205ac0568fb503f616fc79181030eea15947ca8fa323f63eba056c16b0026375c0268d5d021205242088fa3279e143c6648c3b0cba15947d740a78026375c0268d5d029202cc751854703e2029c0608f9a814f02cc02683f900463ecc7d180a7015a01ac75185470026375c6ae81090292117c26a9509027a33243ce94cb10224d8a060c04d01662f6c05380ad081e03044b581010a16163c77740c1815a02cc7518001216e47dc0f683111df502b60598ea30a8e004c6eb804d1aba052401b8049015a332407280a707f22f6c7d1802301823ecc3b784630f0a55ac3b880d1085a0aacb928f2281cb02cc75185470187004c6eb804d297a3572056c0ad1f4603060598ea30a8e004c6eb804d1aba05242008f9503e202cc02684b707f102b60598ea30a8e004c6eb804d1aba052401b8049015a510a059c0190ade05b402690671fa502b60268b7b013b4e8c053409187f60272026c04d1f45016e0618a990a722a42026c091009a004c6eb805b1c8a02cc071810301f603fc0008cc9187602b47d4814f080e030422c84611f36494c7ca80e50f321e748b78787286a523c151945681cb016c72280ad1f52004c6eb814f2631030600994e11bad02b602d8e45009a02cc07d80ff1c4230ec6648091097612e47ca8c4d1f5e4e9c0c8845908c202b47cd83ad299d016e02d80b3a86e013202dc04d018202cc7d780910106038c08180fb01fe00046648c3b006a10dc2b480131bae01247d4814f080e2d8c7cd915107e20fb422c805b2ad503060598575298630ec7d980b31f5e12ec7ca84011cca0d0c66440b38026375c02684b91f52053c25e8f950aca0d0c2a08fb323e63324a7180c11875024602680131bae13240598f950a263ea40a78091249a530c61d8fa301e215941a18ea903ee3eca060c0e508c63aa2048c0b31f2a144c7d484030026375c72280912f923eca048ce4501663e542898fa90806004c6eb814f0992013428480c1105e30ec8b78090816712ec05984bd0ae902ce0098dd71f52053c264804d0092051461d80351f46101c07893730a1214bc417979b22de000404881f31c8a21547774091812215947d18faf086e03c405941459f52158c060c4c90026375cbe0917f1c8a041c977405b83f607b47da85a51df5002621b80ed00124f1c41182b1092d013602680131bae3a8c0a5854702623ebc02d8c3b20e615fc25d8f951f4610049e3942c80b73a8c2a380131bae052c0248faf1f4615fc0b484bb0a3a144c7ca84010866530c89387b500b611641d683af0181016e20083c524861efc0f4882300de125c08082b1000101360e185068027016c009804d064e0c6c2c8404d80263a8c2a38163028a2dec0a881a7030a1ebc3c7804d00263a8c9c5815682a3058c0098ea316f605440c2c93d1ab9055ea468e44828b0134009948d224d0136009804d0157144c283405b828a004e5bd8b371f4601347d9805b1992118c009405b815635745bd93a300b604764a28e448027004c7d48d5d02aa3e8c203815f03523ddc07d80ff0002332461d811d1f1609d406781f903da079c7a9411d80020c4c1918efb1dee09cc06740ab8026030a02dd239206a0612009c56f1f5e01347d985132f7639147d18b7b28225324083811d1d32004c7ca93610d9e02aa009c04d1f66149420084330025013602d8569009a055c0eacc3b01e23e8a0abc04d16f64e8c07bccc901d63e8a026cfa916f6055c61d8b37040a39146ae810b0b723d4c0ad856d03aa3e6c02683fd289e14bc07b8f9483ab0814722810b00b603fc2dc8f5302b615b40af93850ac60164a2781e903fa3ad47da41578b723d4c7d4815b040a15b4722805b02be055c7cd84ef0ac60754a6481071aba3e8c29384351f2a0fbc297944e82af16e47a98fa902b60ff401a804d02ae44bc3c982051c8a2dec9a78b371ab9055e1028e45012215b42dc852f02ae3e8a102c05b2f76046c9778c3b16f62d742778f9b0b723d4ca4d8cf11f5213242b28faf1f4610dc102835a8b732dec481456d80b62dec59b85651d31137e0af939c82af3ba47ca405b89be3a8c2b68b7b0b763e6c02d975b062639147c581450b9a33240ab8151297635720abc8cd04ee079a0a2c56d0185016e2dd8f9b09be3a8c2a3856d1ea6055c0a28fa90ac617dc239945b267653247ca8fa3187616e402d80088bef05147d485631d46137c2a3856d00b253242dc41459d463d4c0ab85bb1f36137c2a3856d02c6526c72281a70f5a2c6c2e68cc926261164a67802f02891736207946f005e1ee22ddc5bb293639142e68d5d02163a8c2a3856d28b9173626f94c88b77137ca648fa907fa3a8c0ac804d09be151c2b68d5d0b725d6c72281a70f5e1e3ca74831d1f5d16e66ae85b91f51109611a84248a5f)) (q (ReplayFast.packedGroup 6 0x4e8c5b5804b00da2dfa03bc0212676155c01093a3009652240338253049653fca2682970d42532c07c8d870c5a2e2c03b91070ae6145459c81512a3901de01093a300962dfca44806704a62dac26f806d873e2d52033c02100ce137c5a893a280cf012c010948927465134a7f8b51068e5472025c04b0041019617e8b7316d5012e9d1944d16261c24135829116ca2ddcbd2837f16be0b942f540318a261202010c0672f3e012c0338e0d0796008417e8e3300ca00c403f8283215500c6032804b00ce0f2c01082fd1c660c0470a81f51c1a2d2459b80311cba097c1d08e2501fa080414186d328d9019602580670796008417e8e33060238541728be51c1a2d2459b8d970296012470c80771cba097c03284591cae01b420084bb1c9901b60fa80ed006a01b43cd8803015e1242032c1ab1b2e07d470680ed0296012472b806507f610047288e4d09c2494a03bcd971c3207d45f28e0d01da052c02480311cae06ac0fa840700cb074c0de826b21563892018cbe51c1a03b46cb814b009200d422c89771ca211cc72b8e63028a00c2010c04b17ca383407683cb00ce2d2459b8d97006a01940158027245604dc719808702d23974010807716922cdc6cb814b0092395c9b98b0309920fb4728407f87422faa010c1ef03ea07e470c8e1500423892032c04b17ca3834076806716922cdc6cb803500ca48ac09b8e3300fe05a406d80d91cba01dc0f781f91c320a0c71240779cae052c02484071606143472884d108e6398a032c0770afe012c0328e5700ee39742038067020e2d2459b8d97016611cc58a8e508167012c0328e0d00ee39740338117005e2f940768b49166e365c01a80db0166020c58181631ca102ce03381170232012c5a4913f01b62fac08e81f91c6501de07b80658096398c2bb8e670096019c25d8b49166e365c706814b009201947268be5006a144c72b844f080210d424e8a770a9629d2032c3cb00ce012c5a4825f0dca12ec7268169022e04645f281e91cae113c21a8a7d149e147419e806f023a3872025c06700ee03c41e58b2d00960bf491581192989012e0788e1d165a0f2c03b806700ca2cdc059810f029a02ec1228beb01de07e48d481310096097c06084c909ba13845db814f08be04f41fd94610f390306120855f176d012e59681f9048a03bc59b80b3009233fc2bb857f080e1c5c0a48157018200e402587c50186346c06f80e105ee020c01581632a02053a0b1c4e728dd055e2fe85f90602091c1c1414983f20534024879d208a052205dc0f100ce2cb403285fd0bf20f2c0ab85570aee02ec23c415780ce03c4596806502ae0f2c0b184730aee15ec12f87170dca186c3ae416381e2019470e8067165a2cdc05991a902ae11642fe85f908f2053c2a4816309a603dc67f416381e2019c5968b37016605340878077070a0fec54d8a91027a1e74407946307c60ec41d9924511f9055e0788b2d079601dc0988066829f3af40c48c4e82930e845fd40c384d60a44a5380c280cb03c459683cb00ee019c032813182621cec39e825f0afd04c62bb857b0e6a097a032c0f1165a019403383cb02622edc2bb825f0daa0902098c0f100ca01dc0338b2d166e0f2c098814906620a4468d93570942157a0a4c6ab05ee0fa46f541318daa157a032c0f11c3a03c459683cb00ee01942bf85770e760a3c23b835f073101960788b2d079601dc033825f0d921b3c193806501ef159c20b406581e2019c25d80b3029a043c09d879d102202d4078845900ee46a42bd875d0cb61924032930f126e0e8444e40d1a67e2a7a03bc07709be019c03b8b2d166d01de09880f700ce03c45968c4101a233fc03b8e1d02920e745fd407782ce0bf410180772441034606880f7026203c45968067194e5f34372814f02a30bf40b7414f81ee04c40788b2d06ba0804141963b04aa2b5a0a4c06701ee04c40788e1d029202cc0878b690f2e053402480c7235105260fa81f9018200845f54145880e1e743cb912f018e03d45fd413180ce5e7c1e5412b89925f0207bc0672f3e019c07b83cb05fa387418080c101862cb41728b370166043c5b4879f0f7a06fa07bc06700ba03dc0b3832a81ef019c02e80f1165a034409b8119022e03dc195811da83a50fa07bc067022e046401380f1165a0f2c02e80d101b6036432b832b283a083496f968f052d03c6bcf806681cb288c0bb8a2a81a3019cbcf84168187302c73840c19cde062460340b3979a06246d340ad83b62a8a053d09727cd019e13484df014e03ec10580ad177a33cc01a810f17de15cc830918b035241f404083cf0ad6262411984d101e2101c6dc81f503f234ac03392dc815b029c0c6826909be2f34105857320c205542b58989091208ca053c26901f606a41348be5018205ac1e78bef015a02cc05340c184d205b4830815f1b2e021c26484d109a6398c9e78cc6816702140fc81f51c4a019c70a40ad81e2395a053c14704d2057c6cb8d0917ca04240b69061006a36e42038e5680cf0934033953f2b2e48fc442408181025e8204ec1b71a8901aeacd86c92685004e00980f716f64e8c0ea8013814e3ea402680131bae2dec03580b323e6134c7cd80ad018202740268d5d270a312408e40c1809a35740098dd7029202cc664806b0992029c8f980c301823d4c1998eef1f52134c7cd80370092) (q (ReplayFast.packedGroup 6 0x6c20dfc37f2cb106c655e8012827302d4ab480810a1e15bc562806bab0601fa030c00d00c201aa072cc330332354a052c23f1e3901ae00686c900d61d5c37c856f248101ae36481a901f60034035805d026e04649108ba122d2147c6f586010c0e15ac27c81ec80d71b240069169001a06a403580fb0ae615c42b5875b2dd637e4364930320aa43a4ab4817f02fa4d2c82380a5098e160c49d80a90c160fc41c886588143056c0a98d7c80d71b240d480fb2ad20204287800d1eee01ac2b8916880d71b2403f806b131245a42b984c7098224ec27b83bf2dd609041c185872eed01ae364856b22d100367bb9569010206a41a7850f037e003407281cf0ade15c403580a10d9255a444592a725921d048b9874b24c60c4c2fc860506fe47941f9826526be0a4c09c40a18ae202840004121ac3a29c2050c0fb041a15c40fb86c90ade03ec09081b1041a08144c58571037e55a4382824523b6091c05041b18d560c3a050c7050d921ab40508179172a11ec04c8a3d0a9e2902050c0a10e0a1b2418b94eb285206c4b134247852a0794aab831723ca0ba48f6424581f655a418983110732091438f837b056e0c82122c5f91ec108369f78120840b15c468541218ae2342c2b881bf0d9255a40908241085211ec102870905b617148fe42058ae206fc09084290482081432b839900020aac51c8d8b07120262102d5690b8a34920fbc37f002501ae0e780e501020d3c36481a901f601ac78981f6839f039400681a901f655a4040850f069e3ddc0e7806b1d6607de30086070e0e5f3c0f6c47f04822de20e7c98903da01fc16d96090622560c384956903ee5064a0e81cf048211ec91983bd07e107de4c481bf0aea1bcc28c8429024107b63a587570e3a15d4a7681ec81cb15ac0068f7701020d3c36495690a1e464c072806b2f9e004a072c56b004603942b481830982161c2c1807f077e13dcbd9407f86fe01b2006cf7701020d3cab4850f2daa07dc0bf800d0ad6008c0c1802306ca1b244c39193070601de2c3862704c50036040834f03ee147c0d480fb01c655a42878f77001a544c0bf836106c60d94b6a8df90d92020403b87510ae250643ab941d070609ec9cb95d1048e096c4a9807f2f76083495c8579040908360ff83550b4e08161209109040a2bfc8038fef201a37cc0fd8976840b08442324077a3b615d2006c081069e06a4b6a81f71eee55a428780fb040a060c2b7817f06c24a9c87483631bf21b24071923b12a601dc8c983832f760914006847b0419091607192b907da0836120896518ca400c6c6900b0c5e3f8c0aa8ea8840b5b543788571098d07de0bf8f7701020d3cab4850f035207dc377801283ef40d40fb831106265b540df86c92ad20814009856b0ae21bc49fb90e917ea08349ac8293027208fe60881991a6908366fc81ce840b40d407d81f706220c4c6fc81bf0d9255a48c8856b0de24fdc87481cf26b211ec14981391bba2c320fbc17f06d240f41188662837f06fc3ad86f30d0907c6191903c83db146412041c383862a020f3c75d0025076e83f922b022e0daa0eac66f1571074e58d80c68307131cbde81db0306131c289851f03aa24a40e9817f2f760d8421841db898e24a42898e990ad2079c0ed8fb283cf538c7e94183898e060c0bf81d52f7a074e22782110415060e263816d035203fc7e98373098e05b449485690a2614740e9900f1716076c97c94d3189a060c0e190bf1501074e26385130ad2075449481d30422076e6258f1b0ba5075605a84c683a736345ff818f188639a20e1ca750a9a29da0dfcd11038605ac0df85d10b0906fe0e181bf020603ec3f8875b0046531c34285cb26fe09041be86e909f625943ad87f10c5e2a0a0dfc1c30eb606fc0819706837f070c0b581bf0eb617440e941c38eb61172024c0492be106fe3ad845d03861d6c1be81bf0eb61ba434241c382ce1d6c08181c283a73bb426041c38d9217ba0dfcde9268501a628f8004804f009c01686d500d106f6007857a836f37247c88c311c7205047c741ab946a28ac2a68a28832f35dc69f8d4d177e35fc986840703f200d4ab541938b5258ca0c2c95305ee24ea0b7d3eb070105a635f849b24b6223c38985e10bce54e20b1c6c30de9055e3a9973682a31d4cb5e414f8c4246f476c855e81cb02dc39080d707fd02de39083750e3a18740728a6b029e039400c871d0c3a1c841ba921502fe02dc53d414f81ca1c7430e8a9e81cb006438e861d0e420dd490a837902a205fc0a782af01ca399c29b8a2a82a348541bc845500321c7430e872106ea05fc0a7c001202a26947bb841682732afc28b407b827201ea0a5c1ed05850526318829c828b012c4b6414189a2065a021d4db008504f63a9853e826305b40c9411d82d224f207cc70908dd03de250814081e30b7c016811b1d4103be367860c81db012c65e40db8342339a06cc63f090d030e59095788177187c22640b3a4d61122054c6a70d561a8c25093af065d01fe250822880ef130c8f1822880db20345f740678ab213fa032c04b1692019c5968b5116722d5438487052f9e456c032406781662cc45c486070c021c2423f8b8108c602a4542404b8042532ca44862d0096019c125825327465134a7f933b052e01dc036807f016715ac5c5407fa26624740f290a080db0084a44806704a6) (ReplayFast.packedGroup 6 0x3dcc61681911efe008c2b78f811ada3de2016c04d070608d41bf97cf00020164083802d02320174b6a808100fe05340fc92df02761e643ce916f225e00ec022856f097653bc227821119d1011666e8ffb18be123c241963c8077101c581840b08ea3fac6a29004805f016402e8d9b1c6e325c185814d03f2386c192813b023a540c3ce8e6128b2393a001c1a90ad603ec01d85730ae200bc001805d014a53b4ab480810a1e569423d81370232015c1088705244243ec25f400380ae55a4040850f001a3ddc00180451772309460a818f17c20394944839b187901160c881991aa6341469c8d4725120e6c6af4003805e015c2b981a901f6038cab480810a1e00347bb804508c6000c0c88199086e01ac6a48b35296101ae0358d071aaa34ec944839b1ac101ae01a8463008e056c20394b12ad6208c0fc81ef03ea45bc6968d292c7a08d4a134003805e3ddc00695690102143c0d480e301f6018402b804508c6011c2b9806b175a2eec5d781f902b6000c5d4931300fe55da001cbbb02b62eb40fc8047000613249b9807f920e0cec46c4003880e118c02392cf174e134400188ef243901ae7bb800d2ad2020428781a901f6015c01780450ae215cc03583cf1842303c6139289080e110c13a89610f0a20c412884c909a24b3c5e3406b80ae063c01b802f1eee0034ab480810a1e06a407180fb008a011c2b8857302a601ac5eb8be303f2101c2868cf909922f0ca08811f098101ae7bb95690102143c2b8857300d607f40fc81f5183a300c2c384c680d715ac8748df902a6015c01b802f1eee0034ab480810a1e06a407180fb008a011c2b9806b259e01fc203850d19f219fc2678bcb0db20fb41f88bd10c9e168498181dc80ff15c42b98c35251202a4260406b808e13249b98c35182e4a241cd8c3e808b01145cc8b8f172e063c5c88b9b25120e6c5ce4045832206646398c6918e231bc944839b18e900be02b856b0ae215cc0d480fb01c655a4040850f001a3ddc017806b008a2e8c0cc8c7880d735dc0cc8c56808b011c996910903f249ec4c48045177e317401b84072a0a14343cb84c9259e514c5e74045808e4cb488481f9131243a493d8035033210dc6bf819708b235bc7a683ec805f015c2b58573035203ec07195690102143c0068f772daa017409b8089008a00bc0b040459746064464a402f805e011460d81f9004e01fa022c045006a06447138e5f03f2056c203850d099201aa044ce590322315a03fc06b179e2f9c0a6848f08b211841f68c5080d7011401a8191086e397c6cc8b6302b6101c0a040578ad615c42b981a901f655a4040850f001a3ddc0d08057200e57947bd8c611e82337c0ad840703f222b43cb806b00ba04dc6f9810716d101ae2b585711e8226247d592890736200202bc56b0ae215cc01d81a901f6038cab480810a1e00347bb806b00fe5b5402b84c90112358c7df8f5d19963ee4794803702a6011c0fc937281133ddc00695690102143c0d480e301f6018401d85730ae215ac035807f2daa015c26480a70236491c04480a1073632da050c0891ad6011c05080c718322ef462d81f9006e4dca063c463008e37e401a94d50f0a2c6c861817f2a264d2c0be903d06c60cb41cd8f3d1e86031c2cf8ee529b6096c67d40899a963dc465f8c291eea118c203815501125352053c6d526120cba02bd2cf014e035c6a58f71197e30a47ba8dc308c6535408484d1209a015a06bc0a1073635ac6db84891e79029e0248d631bb23efc7ae8fb919da3ca401b810909a2101c0fc921c80ff0194053824108f601fc09b8119005e4edc1f840a780fe0174053407f879e4d9c96e406b8ad615c42b9803b00c206a407d80e32ad20204287800d1eee01ac03f80ed079e4b7405081f901ae4a3c12040d78ae208cc96e857320c215ac23d928f0272035c8504139880e05140238bb52a0a1dc458d82ab12c103b62b585710ae600ec03081a901f655a47bb805d026e00bc052847b01ae009c1f840d78ad615c4327847f0c1203b406b96350eb903b68a08398814b1204120407f88b203b402e8031048101ae2b8857301f65b549448fdd1842038c050806b0cb617540528f9d198a3e940fc80470ca101ae9ad875c807701fc2b5803b010200340bf951300c7442c5b68860807701fc3a6856b0ae215cc39281a901f6038cab480810a1e00347bb806b00ba04dc033802f0076018c09c81b10322560c1bf8c33109e2e6a0d8c10700ba06c45f08be303962f0a0d8c05d01c600d40d88d9118fe36546c981f9008e118c0ad84372ad906c60d884d100b506c60e48e3c8273011409c8e5f17ce39647138d9902b600d421b840703f22c0c0a0d56b0ef2394a09cc191039230e2031c16101f604e47b780631c6104e607d81391b7e418c0a08e2e8273101c0318c8d1cca2f62031c191109e2e6201dc05d00763dec7198dc31ee235b47ba403b80ba012408b87072b061b3c1bf95031f56018c0db8fa5186e3e746628ceb03f200ec0ad8ff880ff04e401192410272156401195690102143c00681b100fe322c0bf407fa59201fa0d8c1390ab215a401180612ad20204287800d1eee5b5409b8117023206c40a78383009906c60d895a1125906c655784bf0e0e540c837873d0bbe58240df41398102003493181b10272017409b8117005a154a0d8c5750a86))))) (q (q (q (ReplayFast.packedGroup 6 0x128c3a6870700323c2491092e106ba582417186ab042212fc117925306d900ae01f83930946041c04685670ab615644cd88572446038406f90ab1b4a00ac041946f01620d746a7809700f102360469582820f041cad4407b80f63c2c6e284cf1b79041e96f92b3007e156c73b921281e300648408eca818b37d47a5839f1e0501e67008d9d1d0e3ae403c8e8a812f0c64249403f80a21d44a1f82db118200fc06f9213072900fe028874d05b60e4cb0480510ea21d4c04b913b072600fc39b90c90ab2159c46082db0d9e50fcbad9069066a080c0b380c520d6078c019c6cf0e0e494c43d858329b6501498183b90065031625184c6812f00fc16d8393044a0dc436787370e0e4adc9818e9a807f014406287510726405c30285f9270e56a4ac182db0d9e03c4a1f943d02fa544c04b8ea12c262ccc01f40c580a2553c3a6838280a3031402881072b520e4c938875309461d4457582c50032042433082fd04cd0426a9b880b0aee36ac2569652820f041c38380531a390236ad488c12445014e16a8b37060d014608380c505aa0e4c93883510ea6128c3a687070e4a159c2ad87330ab21cdc9818053213a43a40be92ed012e042408b826b01460a7c10082cd01060fb4981817d012e2e7c046801902322ecc5c980cb00a21e2208cc019260605f404b949f2a06113c1088cbf1eea3dc46e18c291eca3dac21a8b62822f0b1400c8aeb04ce527c6ff4109966e5d6c48440538e66014a083c0c505aa0e4c2518707020e4e1c32686cb038e41bc2b3930304f64d2c84e860b0602162426341078726031407e81ff020e1ccc2ac822924ed041e0ff9581213a0bec43040fdab520e4c0e395290602128c2b3873324ee09ec26385892c7103161c9929d05aa0dc49388753094608c430485ff05aa0e5416287070e4a00645758beb15b24e8c06282fd15c61134399950281db012c65140e585e21ab206bc3e114c9033e76e92f918c902a67e3827519c1010e32b8042814f144c2af408f8702004a023c5411e3500d60238407006a0a9415681d3131d00d6047803501d6011cb1e917104ae1dea050cb371575015e90c8057002a1c949ec80a10676029a050c01500ae15149ec87250142029e5288a5915e2153cb71819d114a288442593b921cd028600a86b108ae028431f854f014d028631487251512298c0ce8a272ca2112c51e4057802a015c050821b14ba2a3419d86b10c7e029e9dc8f5e8143015c00a86b70a721a6497291c51d5a1abc44a8a5114c628f441b833b2dea16cc0508a890c965b3c15c97748143577c8e18a8680af0054392842100ae028429c869906063ab45328a3f0e121fccb88838303cd028600a86b70e4a297454c833b249e29bc38480a10eba004c05383830c9e089424f40a18842192430f9119076e29248118a3280af108400a86b72552155c0508a5d15560cec3588639014e192468c91d90c3e0f5c9f285b300ad029e52e86b106761c943ae8ab100265accbe7838312f21fcc73940a1802a14e434c92e51d5a02845268a370c4a1112050c89b0ece225441b85570d6e409428083eb0342000cacd903302be0e140534015802a2ad41818a97238a2a2c2ab80a10152031e28983ea815304c400140a18aae144c18e80f7000500562a18a5b27b22abc319801514fa45e454b978f27de05fc7058a6d003a40e435a8308802b4f64557872527e206741bd80152a264842044c2c12a6901feb74801880ef496400c406b8a720062006c16b001901864b7801880af1b5434094ad01fa1a9c2c6858b040e1dd428d890e808b01140af857117a605b4022857118be01142b8802318ca01142b88d6d18b101160b2816d00ae00640228c5502ca05cc0a2815f179a051c0308c610ad6318a030c0eb195501160b9815f02ca0064022818f1772101c03097c9131101862b58bc080af316c5dd818f003101368c4930128920a1c3108ad6808b2f340c78ba68007000c902802f805a000c03081a92ad20204287800d1eee03ec000802f008a3f646a880131ee6330461680230ade57841c18db31f023de411a8f6308c6101c13a84ab019e10d40fd81f31ece3e0c2c38eea808b00bc0008045009a008c0098db3159901367e98db30736446a022c0fb008a0004009837f1b660d94026839b199901360098383000201341cd8fbc809b00040fc80fb00b2118c1cd8d6702a6013488d84070ade3f0a026c03501c61dc424e877f00ee3eda022c001002636cc1cd8c44805f000407d80e32ed200bc9b7403b8322063c5e0402f83f2016403f801306fe0e0c1a882db25be08d4b04802f06461ecc67b803b1a1e2fa4a2981990f2e082ca82856f1b0500ee02c810f1c4204ec3cc87970f4a54140bd8d830ade15a410585251a1500be0fc8059005e1e143c4878316361f043e4916f007601145d28bc1181a063c0a9827303ae541452382b528122922022c191031a31f46988edf029607ac51b8a49035e0bb201dc1f900b2343c64b8be91c36054cb1e82730ede122c15a402f805e325c5f48e1b04e6263a017ce21005e063463e8edf019500be5d29495181900b60018061035203ec07195690102143c0068f772daa017409b8117020e4814026805900025f3c17c802f005a32245e98dc71bda00d40c881f91bee008c2b784bd1bf637c46ef8463080e056c24e402d805a) (ReplayFast.packedGroup 6 0x1744998ef880bb1d643ab893f206a1c5c11a844a80b708d435b875909461d5c15786130c464d6c02d837500ba0e141c580630b6a562443688372dea112c51b4063a6b60dd416d86330d6e1c1403c8a3714860cec35886d327c2411c2d990cb284e018c2d74079a6b60dd4311844a80bb1adc1ba8613055e18cc3f28ca105e622942da833b0652295c8e18a3680b7128c9ad8613055e18cc35b805d0fca328445285b30b6a016c194821700df5cbc51c405d8c260abc31986b707120e2c51c805d00de29a49b48a4d0b6636c2037c6b70b6a562443688372dea293202ec38b071228e41c284a30c260abc382801900ce29a4ac4886d10d621a486087cd203e0172033c2d3285e406c0f2806382f208a202ed66f0a920b9435b8d812bd20f5c2f58239015e298448e8a632e16299a02dc6130509007636a978f003a0c22029c6c9062613ec44694d080a32a8c10d8ab8808300243ae403f8082006401f8ab700a2014c55a84a300ba18a402d40418032018c020405d80320104536805d00c729f429b8aa080bb01440298ab5094600fc55b8629033a12d4518404180a62ad40208a7d0c52014401f8019033a2adc2518a31096a29b402dd27d00ae2a82020c05100a62ad4251803f156e10b400c805b14622f7c157842f2b7a29b41ba804080b7014c55a803f156e00648d5804080a7196c028803f0e161d72028c05114b6016c01f8ab700a62ad432d801900260dcc51882af00024b4c5508303238a2a5c54585570155016e536803f156e014452d8053156a006434c8aa080a7150c05b4051803200fc55b82e500830054550403f80122a841758687156a183c01f81f716c247e201fc00905d62a843438ab50a7201040288a6d02fe382c7338025096200fa028c3730025010600482eb15421a1c55a860f0cb6004c1c084eb2a4e1d1c54b855b168d00fe44b87d7120e222c8fc8a47069629b201ad223009500ce2a0969c80575eec7504029aad202042ef40258e221c4c346868f0bd201041ac401f80121b5c3ae870506a2007cbc788e90daa0ce4184401f80122acc54a8019249e2a7a00dc6af0e06178c43b9480801709c4661400980121d4c251874d0ea20064005801f004a15ac39d855b0ab200a401585391542290454f8a8515221abc30797490c6a03cc44b8a9d1096006a015c17f0136225c425803300560342019ce471c7e38341bf839f073a38947198851068a4c54134402b8c1e00a4705817714822a14548863501e62a7400dc01b2289009600f8019001600243a984a30e9a1d44ad4817f0052291452088d5148e234401281770a72398c1ed881880530e1c014860f009e0f0455088f511f21fe42db402981a222ec54f401f80121d3400f95a92b46006400587530ea21c1c55a8ab1004a292410c950d015a2a8c1ab8a5d0fde23a43b28db51531007e00580190ea61d343a8873b0ab6156455a8ab1121a2a3454c8aa3117236d410e8a5d10862aac1699149130a573c524400b80121d34537801900121d343a8800b003e183c5368a652902225c447884b222200a451c94732c4a16cc9048a61090a298c2ad802480531b3c1cb95ad14c65ba4533401f80121d4c535400b80121c1c00588e91499002e2ac86cf09460b941848513251d00263a684a30726002419b800b003e4e1c2b387071a3a2cdc43081e3118210ec3268033098d007e3a6839300120cdc00588611a3a0b6c367870700521cdc00f805303fe03f41ca401f85b6582408d801f25da3a6c91491f104860e0a014c74d0726002419b800b10c2347436795a92b06007e967808520d5002e4308d1d0e0e4acc2ac8143166e556c9c3910b2b06553c9a5806303fe17e46bc820104c62422004c00b05aa0e4c004856b270e1c1c36793c301ba560c00f8ea1005241c200fc2d5282a5eea005c0090ad61d4c3a6875101ba442cac1954f0bf20204acd957d0706018c68e88611af239e2004c051007e0024005801f07264e1c3a984a30e9a1d4402e941f210243a40338087010a0fc42ef807b15262a5c02d8a950b6a3df200fc39300124e1c01580510ea61d343a8801f0caa432482f95430705007e0058393005600fc3a984a30e9a00647658e8329560d7469980db1d0a564464d853904ea2902005d5830013002496f802b0e6e0e4c004822b053e43242b3803f0ea61c1c0059015003e05c408d803503e1007e01583930e6e00248648753001640543838115003e00d674d8242803f00ac1c98737001243243a99015007e128c3a6870706d212cc00c82111e9d002e01f85591915002639b85590ace00ac01f805107261d4c251874d00f2007c004806f001653ec840803480df420401a810101e100d606d801880174b3c6d280e700de07a4840803501620d7458f80db17e6101c01b945f0016510a01ac2c500323b2c1298e828013021c0a392e1018a0d740048171022a006474d838321a60842004c35d0162039c2ac94c901b635e40d380090f5e0e7c8b78c0f212232c200fc4a30ea600fc015856700f2014464d8e89003e35e401f8d1c803f3a2c746855917da10dc00f94c91b4a00d473a92e12101007e7468bed086e3a2c14d8d131d9600d41e88e751b3a4b84967400999763d747ac8f5b1d0a3c142038c23086e4d1c0048f571eaa0ed400f40798e6e1564399855b0ace00fc02883930ea6)) (q (ReplayFast.packedGroup 6 0xa600489910022117407f802322961c1c00c957d02f603a483e81cd2ad200a42ee86c30ac103a6004914b1322532407480ee82f70024009417980122644008800908b900ae367800922962644aad82db00564b2205ac0b525ee0c720b8c0a10ab905be031801282cf15040e241618d6e2254451925d2901049616c812482b719b409c40a78af6029c90f415980ca23a20abc2170c2e08ec4ce41538a7640720a6c5fb0c0e4594bc9845282975bacb00800c828f00042b584fc8113191c04440e985fa003202cce99157600ec4d292f92996000411a825904ba01640c181391cce36246708ef1021603a40f98147029605b4209850f28d607047bf87bb02a653720a5cd892012338c2039000828f0b94173800d1efd00ee01d820a825704ac21c4051800a15d200ec01d00a1051600e81d480d300740344143803a05ba0a0c01d162102b600e80ac827f00746bd4139803a084209bc01d103904c600e9590825700745634121803a244208fc01d1219010600e8040823300741c04117803a2a6208ac01d1519042600e8a48820f007455a40fd803a2a8a07ac01d157103ce00e8a6e81e3007455540e7803a2ac2070c01d14b9037e00e8a7e81bb007451940db803a0dfa062c5b1153902de1cc864b04420c4414c40a180121b342ac93d5223e549c8ea92630bf2181428984a1016e4f0c00e837f014102de0049790814355a4abe808f094e099407f943881232bb467040558c8e054410781568093001c00c4039aad20fca017c02f00125e4400b802f0012403c801952727aa05fc73480d1090a00e40bb854114c100e600e80ad11f223d45338279148100be00e801727de05fc01780ad266a18fc01c8a671306382c3f880d10c1e06b49d8828d070a225c4478a411096407c0ca84f2807300748e280ac805f39a42518e62802f00bc00e84a1002e05fc0028567096215ac05b8df906c6254c26092891bf20454a4f817d003a0104062835c805f007405b801702fe37e4002856b0ace12c42648fa51d3a3e740ac840701ea142441688330f2e204401789530082196c24a80a1027e3742017c36722260b547c381db1281005e05b801d002e00142b585670ab2155c25885490096328c7638ecf1c1a101c01c8da709de3af42308a85005e2a3201cc01d002e00142b584b11d8e159c76784070256383200bc01d096202dc03280050ad6159c2ab84c90942036c01c8e571bce3fdc8d487311f3a5f04753840307fa3f547f390a509da1ab484f859d002e0dfc1c182e10ce900e67ef84a10096132404884ed003a03740c38189009600e45fc8d7d1f4a005c1c182531bd6015201cc01d01ea012420385092f8220b45e68c851ba233cc58d801728ae0e0c12c82531b5e36dc01c82a926e5037672e8d97080e0564bdc4091812203747284091918a037c0ac809081bf336c6f785e51fd9024628497c1106632140488de281b7019402584c909de2cdc669873107f603740c38d7d01b631da06ec3fb1cba324c06dc1590a12024441940a19bf213bc6bc811b166e2b0c5ac92ed08c22cdc05040659bf20192062c6730cf2536a05ad2f70afd02866bc8b92805f03ac23083f7019a2a3c3c590d1255d001600e80051bf215642ab84b10a9200bc5528a85016e02841f38aa0814300744c18aa2805f00140bf8df902e602d42ac85570a9214e482d802f21c60a248a1876511324a6443280a114b229443f896e30029028616a84e7233a28b42d58a2e805f14e4547841f0a5a1d9444c929910ca297c8ce8a34800b02dc00e802f096237dc050801d09622e2c55d8faf000a137412f40a19cce043c264856920025edc804403b8076343c0cc8be8805f0074258802f014102de00e921b042100be00e815f09e213a4ab48081005e143c9ab8b8b2b7e0842050cb5b014102d600e8aa30ab22ae42ab801d151a1a6c9f78a6e8163192c30f92e32d7a113c22682bd1649025e8c78002811f0074047408d801245ca043c01d03ed014e4458052810b39fc09040538d9e468438393c305a60d2495d86ff00a612bc20683068107584400c4063803a0e0a02ec88b0849008615783aa803f0dec009401da40a00243ac802100ba018c00e801f15f9007600e80210012018c538401d8012008400c805d00c6020c0428a35033a297c540808702fe0072043ca9b0d764cd48e48aa4810b00840418009235628d2041c0190106128c9ad80630042002405a93b314e22a049498aa4810708d4010808280c700843ac800915660084031837506ee020e00482dc80f32fec9698c1880c7128c9ad405d8eb21d5c02d40218eb21d5c010805b807e2aba010c4a326b6128c38b802124fa016c8d58a23003200848d5805b0e0a23a451480212356016c9278a2a80430174031805d0d6e128c004863300f20674041833b0d6202141c28389071639fc3718a610c2201bc27293e114c60a8495c8b1302fe299c29b802080df16cc2da806e810b1ac419d82f312f20aac2d985b5045a01ba041c05d01060e24526408380f20064004819d00ba1f9445090ed0fd229345278a550a6e0f8203dc5b30b6a4da452b407986f6017602d8759094600243ab96d9145e01741c58a21143e0cec35891c3145a16d499193ef0355017638b8a2f14420cec17982ab0896287a02dc05d00b6018e3ac801f14d5017602d87590946) (q (ReplayFast.packedGroup 6 0x1bec17a824f0102057475a80fb1b0a2cda002c0050036155c12790030ae20442002c459000a068406340058036020c0b88635022a059c00291e70222031e07180c682231b1c49d84a10ad62e0c0c086ad061a3e7a002c17101fa144c25080050dde04442b58b831dc20602088c6ef0d8e1b5c250811103022d5c9aa4111883e144c2648ed116a63b1448190d51b460f5c37597c108ce044441d881a800b144c2ba80050031059e041801b022a183c0b38197033a225c45291230d121c3a0cec60f003605c4289924d0c6a207c42586690cca0a842d982ab033a0f5c8528467083e4da4520419d8a265bfc8cb86c710be43542b58b4f1205065e90d8a8082cf05c40cb411582e204540b381978032005c29d95e5201d05c6299802f0031059e32d805b022a1abc90d8a812dc622843b19679028704e400c4115822a486c06f41158cb6016c07a96e3114a212c40f8513094209bc23883d7027e1b4427a80e3802e0062044c0890031020e00d807f0106037c07a8117003218d4044d17901f9020e904807f0cb6022402d801b01ea0504b7188a51096020c2d9904312620372044c07f01ea045c044801a8107150403f80f5022e050400d80830113499407893b921c9020e08b86bf0cb6016cb7188a51146216c42588372d1a03c407086b12412410431283d52842071492b85b30b8e06cc06e953d079a1a9c35192f1054e0784084407f803618d432d8083011201fc228926517ee016a03fc089003601fc3078a9100d643c203fc0890106006c87088a51142216c87692090b6601fc1a940899536020c307801b0cb62a94058926500b61abc04440b180362a9454d855f0482150455683f507be01ac7f74089858e0062041c01b01122a0404180190a762a948b696c28113020c00d90e1114243b400c96e9011229da051ca4f21e62952044d0e111421d8c452884b103e205c2a8860f090a4cdc13790b908e214ec49a83d907ba07eca5286af078e21742e04083803646bc54d401b80364fbc00d80ef151e04545418a8500e30c0c00c401b822a006c544860f14c601c454780090022222c2128385147a0654a7383c114a221ac2ca92a080e32a1408a80d114c5006e08a855515161abc00d85010a262a0c35d807114e6409c44a88370db616cc04181c10d09020e00d81150aaa2a2c0388a73204e225c3e8851d0a420aec1608a3d01060652038c61f0aaa2a2c00d851315061aec28e85210a0204540388a8f0146591451e864b05761a042d98241211a20dc0b040718036147429080090112050a00dc07114e6006c0048647033a054200dc07114e648240388a730a822a3c2aa8a8b0d6e038cb228a3d0162006c33d83d5089e4cecbc340b18a820f5405840e3951e01c453985551516028e4508763114620dc35b81150d5e49840b38a26803715545458a8f0d6e01c45398541022a1abc531801b147a2114aac8a27114620dc0e2401b8aaa2a2c35b807114e604541c4967f00360b3c1688a510146228477f9043032d028e2a0922d21fa4b5c54385490da6545c2bb814d282901c62aa8a8b037e2a0c9ea8a8f150a04543579753111e407c35b80a311361d9c44a8837112e216c40b8a83094223ac47381710daa152407b84f503922a1c8e193690b9e298c2d98eb5071201c436e80e309965b0419f850c83930f5c35b85930c72165c8528772837f04542aa8a8b0d5e06fc0e0c009151e5b9c54241bf899204542aa8a8b0d5e2a14900854927ae09020b8d01f20a6450c9619515150e1d8451e40d18d320062051d6452e1628f2030c0750486028a014c44711d200a454f8725003205fc068853916924e7c5a6402980525cac02d4029888e16cc014817114ce29acb40806b2f0100a62d9805b037e2a7c0308aa70b0218e49509209145e4a7c0148a7b042e0d349724061953e016c35784470e4a4da45228adb043201820dfc17b00b505c602d85b502c74fbc535405fa98e483c09880fd298e039c298850721ee04540b8811724c603c41ef854b02c6175c9bf805f01163cd20dbce7f074a06dc3fc810714da255c52d41b78d6e5c3c60481088043068401041b1947e470c54941af8daa0774254811b004e49dc21841ad823249dc03140ab801202aa0d3d1a30031050e0048143002506762a0904107aa02c42be844e832b065c0ca8a3483332cbc00c41979456006434c8a2306064fbc51440538e9e014a0cac00900220e4c04741918ace004a0c7d0af00490636169979325825e4c09b41698a9a05a205ac641016a231c44786890e2102ae05085590155061e004808e82e314640b84157a07e225c44a888f0fa21f7c8298157277d060e0d083ea82fb14cc0e2417b8d6e18cc30786af15cd05e64ab88a12636451c81d40ef87260042074d03f14b502d610c838d0c821ca2054c6470abd00d61cb8010805705fc06a40118012222c004966500222a7c00486cf0e8a008c008914b1322248452280e7154e2a2454a82eb0a7200d47e38ce104ee45f4b614029953e14d453d40118012264400882eb005602a4283831d0052105a054c009259255f4004800105d605ec4908991002202d48a580ef195e0744074978302f2063c05680c50152265c01192a7007d05e67258275192d03be51c8a3f14862904468821d147900ae0158178805300244c8801108ba00a4015c02b02fd) (ReplayFast.packedGroup 6 0x5cc24d86bb08b2185444d8767112a20dc44b88171232245435780310dfa196c26692bf059e016496f8a4b042a18f40ca8213233a0dc452f8bf100320e1481283a503124c9caf7405980860024552841d0a6a223c8889335117d01569ed81952542297a021c009204e52049728a81008614cc336405180122a94901962b150100ee01880330a7200b4540803b201e480c00b8a9a807715242bd402d806200cc0358055007600c4019802d0bfa180c8de96bd1d76006c807854f0a962a049ea8a74805b00ec02a8b8b00a200c400c801300b2082c0b2802d1e720c0403e4059800205fc9448365013e01f417d959a80a3016401d801901fe15d4028814f25f202cc8ff80a880fb3bc400092e72cbe318c11b8a2480b300ec34285b31c2215a42808055006200ccbde92e714fa01640358e4280b31ad435b973b1501015601d8031006614d402a816d0ad23ce4708900f2f7a318c00c8b8b015e06a40ca80fb1c2e024400d40558076015400c8031006614d4bc98c630aea0144057814f0329015601880330a6a402402a85490ae9015629a841d25a2223c8888d89021a225c40b96c1085a453c8d380588077068401880330542040ca1b803b00aa14d4968841d1b12225c447889b102e44443b3810d074e0e1400880150e7e4024b6085750a92480c8a7805982e60164a3a403b8206004ca1b9569010202542ba861f006200cc00c853900a201940c9855f0c8e004405f9289007501560819437006200cc53e873f00325e6c29c80591efe019480495130db2404433b867c80631b5ca2080158032015401880150aaa2a5c1818aa0802b1fc455087f10a72056400a403180aa0064251807d0fe200c4250869925fe29b203ec019001e15bc03e8303044600ca03ec223152d01562aa8ab6805f015400d804d2902223c80f807d1536128428980190a7200bc05284a3063a004c04b86d511d24bfc635845a812f006400b86d5012d029600b8065014a2cdc947407d8a9e5b8a02ac1a700350136a20801127aa002402693eb070a00cc3579481111e44448298019058e14e406b404da8824fac0048033083e00441c293d5152e29b42a58198808f4fac021c6151502486cb1580b0807b5de40ca4039806600245528039003618fc01e87ff27de090201ecaa5003618fc35786170c2a28ac53b919d0dc2486c904824120ed00e632480390c2e185451590f914ed00e6384803300122a9435b86af0e1e223c80f9645148208aca668895106e192421e903525be450c2a4861b0c16010c20c803906e6087c9288a54807305cc53b86af0e1e22643d58a2b007206842b8801902b6407201cca2b0d5e1c3c44b881700c600640ec81dd20e214ec057813325461312019caa1006603f430a80310072006c01e9173154a1854357870f11321eac447901f15221aecb228a41087a40a496f9143145605cc2a481bd0342054c00c403d95221aec357870f111e45cc80f8aa52c8a2904814808e807300c401980fd15421abc2168a91007a011c01c8aa4808f299c3578011070a222c52086c1003100f6550803301fa00c401e9413154900f654886af085a00e60a19674806300cc07e8615154200c435780392d3900c601980fd0c2a2a84357842d006200e69ea8aa50a6646dc54e870d27de0b5a019c0fd154229dc01e8039006600e40238541014d011e0268055008e5af202ac5410a261284009844f1fae094c0d6404d809a44a4b5e812900321504028404d8036192c32292f7214a038c4b240398c3e2a8401c804d003609042af9253171a06f44b28281258e4bda026c61f23fe5b1410785412b4a04041c7804d0a4215fa026c61f2b4a47fcb6281292f2645942d4403980721504a95403995222a9435b801b0abe43840de88a3106e01342d991290d0a1914145803912c901368468501246900f653b86af0cb6191c88f801100aa0544b9b804d1a420f5405680bb0d9600f403e40bb80362a4435d85b311ea23e454e937f07be18ec9f28cd51fd60cfc1a080eb08024582056c64702a2004430f8055009a348400d911f1fb6333c23184611fc63f448db8023206d01f62a080bb089e16b40808e6d0a42245a02fc139186e03540578a76806b00d408880e7026201f436180090a62017c095800100461764a7d80c90afd01f601a8111008205743eb80e7021201f42d9813f2b6219340e890b1259603ca03ec07d02ba212c08880350262039c3358041000253ec083885b0ca61934145801b01e244f46c0846119c901f608880412596044401a81310082000400c80e70212057442596290c22037ca7d812b0fae1c1c079817f015a42c40098e6b03a2090c89e842300fa4c420aec0ef006a00643f6810901e6573c07e4115815a0062089c3df01e10446004941300220e149ea8117001203cc323811300aa5af407e804d0936348400d854b083e044410b821901ba4b8c08441138012044c8b9801a822700649ea8117001203f40bf80ad0272152c73380231cd1044607e80f3003202b483a40318a264a3c00c80170272019459b8030800b031c00d80ab01be0074242800481cb031c363851323ce1bec251924d2b86038c42f40c7818e12843638557049e044425180192f5600340098d8501c904462ab851303021284b4e84c10dde044cb00922a818f155c0c084a10a26479c25184c10d8e)))) (q (q (ReplayFast.packedGroup 6 0x8d41a88043071254543fe854902e6006408c808f0316128c09f805e8087010c0028031002a5de4447905306a206fc04295b70ff9010e0028031002a5de4447905300860d445568389018a1ff2021c235000a164c0368031009a010c00d406d800a3c5c2c08593042e1bf46c782af00da297c9b68157112e06ec3e890412a922df4540406d80b6128c157823506a2001400c811900e62a04057853b2b79016e11a8351011d010e0028f170b2608d40188043154a001478b9779111e414c888821724322a0482c8018809b0014021807d042e5de444b888f0c2e14f402695c715590136002800900661c04246888b1485010e002807d1552010c5368f17030e2ada021c0ef0029007600e8035800a01f430b8015009a007e046801a803b001403e8617003a007c01c8035152600bc0468071155900d69f7801f800a01f481f888f20a60b9400f8a6912a20024556401d800a01f481f8895106e0b9435c96f50b66007400f80090086001481f888f20a6407c3598617006a254431c90ff14ca46ec16b40438012001481f8895106e1ae4b7a85b3111e414c80f80352c8a25448a18a390a920444080819501ee0f4c0ad80e6806b001453880cb02ad007600e800500fa40fc44a88370d725bd42d98617007200bc0468035153604ac90c8043150100d6002807d207e223c80f82e52c8a450c05f802780c640d200ec00500fa185c00e802f00710076002807d0d720cec21585010aae043417286d5004e00640b780630612062c0ee84a300d90016002808301a6016c04581070d6e5914084801d0cae4b7c04490cd070a1c9c2a481ae803b016c0458005020e1adc0448727006a0072069c08b0112001408386b700b643341c480f2812749a40d9405b80b603cc9f7808280b7016c04988a101160e2407e83510fd2020c36a8005003205fcb5180e105a650540208b4c80b703f404988a10fd243b404480830daa022c00281070d6e40e41c480e10ffa0b4c06e810301a6042408880f50032016c34d83e1282a144c00d8139029a5ac2069c8a10fd2024cae540cb837606e2049c35102290226041808b0c8218fc31c81090036443c0784083811604a40b980830c82042496f81148107022400d81170126044c044809307ae00d40414093806a022408b8005020e034c28185050a02022c0a0801b21c2228487680fd0936454c299841f0abe22a43b388a31056229440f81290d6e048408f84d908ce11ac087813b012603ac3ce85770f0e44bc0d080cb07160cfc1d440d38116022400d811701fa00d406983d707be03c4041c0830da6046c0b84089a432037c0458089022d04a608b80350252228487680fd028a4d4ca0d8533083a107c06f866d003504a60458005020e1adc09480f30286450c39380f10c82470c08441298286022c00281070d6e04a20a1c035028904a61c4872a800b04a40cc8143000a04a20a1c08b01fa050c00d81c1038a03ca0a1c1ad0252050c08480fd038e5a2c07841c78432022c31986bd27da00620d6d3b9038e04a488780f10cae10840d6808b26160f5c2ab8478838f006c0e080f301fa022c0e2c69b003107069f78128835b04a4045838902874fbc07941298286045c07e808b0252037c20e96f12a7206b431c80f08287050c094c03502524864041409b8cb611f2019c03301350146028809a837f585404d403b8076026a017c02f01350136026809a805b00b404d405580aa026a01cc0390135016602c809a8087010c04d40298cb600a2018c0310135014e029809a808f011c04d41bd88da026a0dcd38d013502de05b809a8367087c04d40798cb601e202dc05b013506b6213809a8357196c96941a78cb6148a0cec975013506663f8809a827b04f404d40998cb602620cbc41501350656b30809a832740a404d418fa152026a0c5d317013505c62d1809a82db5aa404d41679d26026a0b1d1550135057670b809a82b70aec04d4159aa56026a0a9c5db013505462cd809a829f4f5404d413fac66026a099d53b013504c6a66809a825751f404d4129a776026a092d1bd0135048e890809a8237170c04d41118c96026a086c6490135040e310809a8203186c04d40ff8cb60b1207ac2b9013503a615f809a81cf1a0404d40e38d5e1acc52d40d7aef203a2068c0c901a229042a7801b11a2042426492192d1628ec0638a430a6a05d401f40d181de292a064c0ef148202fe525854d147d02eeba18a3e80b7128c3414015802a016a059c4a5024902c63558ee0815b03dc2508065014a4a3a04dc09b003602340588a95015a058a058c0e7156601c454f40ad95662a7c06880e6813700640738a9f0a72471455980ab152a5ba441f876510b6226404d92b50b662572054c7e702ee1a340c7852a814f5be400c40a58daa425c271409f870a0042039d041038e027c9d484a500e6485a04fd041038e04cc0399116812f046c091951d29de0caa00ac015020d025636490992576062c27d40919b1e183c23487ff1559022e01a80f480fb065406e405981fe247a020c65b00810156a1e91bd01163b5c22e404380122a9420e85350c2a186c021888f222222543ef88970fa21abc2649203117e05cc02c8aad2c6a170c150858d037601f453881b900a901f630d858d037601f40d592e904fd01f6126822680b30024552841d0a6a010c4479111117e) (ReplayFast.packedGroup 6 0x2c000800f14e20174445807d147256ccb14400f801600040078a65002f001400c830314cd003e000800f001600142508019002e29b4793805b14cd005e00380050dae00a2003c001001e002c002800714ce12842898019251e005c02d81350149001e005800114ca002c0008a67001600040038a71002629b400286af00ed004e0188004800f001c000800f00160014018800914da00b4019813d005d001e000800b000a185430b8a61208601f2000c0ef05aa1c2400280010026008c307804112a6147c0038aa515221afc81a84db2c0229041c285b30b91001e0118019000a000400980410a3e1c2416a89530c1e001c44b884b0056001430790352c02472c525402b800a183c003889710960c0c81a9601239628fa011c01900460004384800f11d200140188015007214e47d586af0e12090422c802b1d5a40d405d402b800a00c400a92e5112a20dc7d586af0026246448a8a9b0d7600ec2bb802b0a020cfc36f403b8ae63e942688dd102be0b22015cf9d0aee3a7428081a3034a5c647214023800a00c400a80390d5e0004009800f0a9206442b580190a72005c7ce8e9d1f4a4b943b180230abe220c48c89151536014422c9327099a2ab2011c0050ed200ea000c373003200040118549002e157c0028031002a00f4447901f003200e429c807d0c2e011454d9203243200aa022c019000a00ee29c8ead02d2450c0d84023800a00041b98031002a00f444c87ab112e1f4440b8019007214e403e8617001e00bc099818b00463ab435b8169007606842bb85010a26148428e842b147e056c1c8897a8077001400c8ead00fa185c38488e900560c1451f4023800a185c0188015005e116429c8919122a2a0401d80af2c22266408295ef14960f0c01181a10ae65d640cf4023815e15dc5fd85210a3a068c0d2815b0ee20ab444e400186e6008c0d580010ae615ac020807d055e0064384800f000a061403f8045154a2a6c29c81470d924eba022c00f0e1206141b981ab034201f415780050c2e006469e80450192195c0398139005634bc0578078808b0abc00c804b1e81008e1b98019001e008c2a480170abe1164022804b80e604e2022c07d055e001430b80192762225c44787d12222407c0228aa51536126c9a991a70a5205cc2fa85ed047a21e46e68189081203340764045a586450cb7681b080470004020801f8a3e0faa000c37300fa003c000857b00fa0abc2128549000a01a400a91c30121003e00784c90a66002c002801f11ba299c251808f004629c444f801b0a82128418a80c714c229a453681751d5a064c51c4023804614cc0058005241a498c0a780a1147229a420d8149007d007e38488e9001f0064299800b000a003c5328a6702d229c42a08a610c2a468c00f400f8946004c17283730a82003a000c2af03560002007c0050a6601f443288990f56185c251800f0ade0684011801925f200ac057901d033e31640678c5f008a042c0aa812d03521e3407d8b1b19fa2e92015c00514ee29d48d18169003602345404025800a00e4533400b804a128c027802b00fa0d4400c817f00960b4c02f800b0482157c033862d009a532402980c105960bf41298b19073254ccae0865f016617c2029c1652f263ddcae8939111ee0c046d0404d97aa262404095690a1e05ac0c6404b86a205fc00c804f000a036c06a8aa514aa0e240268179129e00542a483c91521002e00c804f004a0014169805f001606842b5804b024e5324bcf979329da569409c806703865be444788991136407c3d58767033656dc0bb8389016a0e9487e8a41066e570454e404b804a00ac03e804b036a0102025c025001615ac029802b00fa012c3f9819c8097002cab480250ad6017c1a8817f0032013c015807d027201640258197031e0e640428c6c80170b4c1a8817f0032014c0278025005601f40058269025e4e8c09b825304960d2402080b702c602141b7400b80be0194a64801900a6013c012802b00fa0d4400283eb0a92019c31695a50fe6108405e93a30732426400a80410d5e0434098816d0fce030c1308167013a002c5204067809e001409c80a9154a29dc5488389250e5be2032c35102fe006402980250ace047436486d3008212ec08681590272012c8628d2480bf0b4c46d8053804a001402984a30032016e29c806480a7013c5528389004a00ac03e800500a6005402086af009a295495080050236410c54e8a770c2a43fa029c3890d521a9c35080050062147c30784a3051a1304520805b0b661bbc02994c92b820cc49bc8a9c80b70014b00936914aa2a7435990fe80a71bbc072404f8012009600280250d9e00640298539015215249c08123070a013a029c01306a2036c00c8025111600ac03e805b00a600ca02dca4111f223d4002805b04f1009602f8025000a004c1a8801901b61a6403380310065019e002817b0c66005446392bb0d7e1454548405f802600ac03e83510032036c02dd043027100960028aa500d62a940028013005601f41a8817f0032036c99a875f004a2d345258895032620dc0278385012a019c00a8aad0d5e135c234404d85a21acc1c4861880870024043402b8056002402d402b800a010c78c823506a2023c55284a30032046401540438086001400d853d0062005430b802f1549010e0028031002a5de44479053203e)) (q (ReplayFast.packedGroup 5 0x7430b968b005d0036001800b000e29b40028001149a00340b088370125003e000800b149a001c5368005001a058441b925f0d6e4094205833b11ba237c0718a391cfe06dc1f2952509965832006c00500160024532800714da1adc3928001149a000c012854f00365a2c00e8a690c724864530831f017216cc0d980848013002c00b40078026000e00393ef000a000400380ef0006297c9b68895106e1acc54d807f00122adc0208bf10d76577cb7a8aad0b661b4c8e1864f26ba069c86381e301f201d2004c005000e03bc03f8003154a002425180190a72003400f83912ab6003a00fc00701de000c55280050002297c00c85390a3e4fe424c86c926da226c3b3888f22220264525826d0b661bec0a583370aee0e8c2a483850a5605cc2f9400d800e000403e8063055e40d407f8f1c8013000400280190d92147c8b4800d0411000e00480030c66001c0778001000a007c36482db27de01fc01087eb12be502c1c2838b01a201f42f9906903be003a010c0050d6610fc52a921921a2293a00fc009000e001430786890d7e1af4ba48897109658a40114009800e0014004801f07160084359895f0d7e1af4011d3ef0361008600f838b0012001c002860f000228dc8e18a57228622843b1804914a9007e00485b3000200144a1971f0d6622843b19209014e293a004c5b30006001c2a4802300420024002860f0d664db43f590ff11361afc3b381b12dc2068400f4021800e000c2d985490042008e384851912a602c40c04021800e0e2c0688385000603bc00082410d920b6c96f906903be40d4031800fa06a4b7c36486570e1203e403086628013001c00093ef087d000e3198007000a183c000803f080a5cac35b87ff0716034403d80050c1e00fca40889b0ece225441b85490b7a16fc020800106764094280850703420eac15980192b36000c0b2815f1aa2371c01b8cf8800f0014000800b149a4db4447901f112a20dc0038a6d00125bd403796452372027c538400980161adc35d8a7101562992003c51f000a00040058a4d26da226c3b3888f203e001c538800907164b0cb7085490305002600484a30016001c53886330d9200140008a4d26da223c80f88950fbe225c425885b0d66183c51c939314d21af48a190ff0a920e14007807d044200842d989490b32036415081d12d2a006a010c0050002002c52686b3272e1bec53381bb066e46ec1778a65024e4a3a007d36d11361d9c44b884b126216cc37d83eb066e0082004c001010d001e004888b1472026c345400180160004003800f14e2008c53693c306920024298945080470014003860f2902225c42586d70082) (q (ReplayFast.packedGroup 4 0x3400280e32c8a190445188a124aa20dc3b1861525ca05f4527400b8016002416d800d044a1c2400380030002001400c8015007200441b8955b0026064c00b801b238a001c0078014802f040c092805502a203a404b40138012003411282db00220dc40b98005000e002c00a8019000600e429c92e5111e4444384800101c6128c009800f021a04c40ae8a8108322cf445f8549035e2a6a009c009001a089416d801106e205cc00280070016005400c8003007214e4972888f2222225441b800101c61adc756925f21c640942d985490a0202b40d980ba80230014003800b002a00640018009007214e4972889b0ece223c80f8895106e1f7c19d800d0206089400080e3070a0e441d283a3034a068c15092bd00224c8444f8ead24be43f42d9968280230014003801525ca225c40b8003001200e400682250e12246448a8a4b0552003c22c813102ba2a0420c861508825c54af7400f8006002400380050072011c017400d8006001c01a80070002000c006801d0da606f2006c001000a001c03e80d7111e407c0058a5f0d6e591451b80270011002e00883930013002c0048a710002010a004c00b000e29b40008a4d0006001435b80250012003451c8e7f001e190405c805705fd0026005800714da000c002800914ca00940008a4d00fa) (ReplayFast.packedGroup 2 0x800b0012000c0778a5e8007000c00080070016296c00480050072003411280e30022028c527801b2dce054c529800f021a155c0d78370801f00040058009070a003c1c88a368023000c00080070016296c00480050072015c00c400f8002001c0058a5b0d6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34953 : (runProg 6 (evenMask 217) (s34953,get4 s34953 0) p34953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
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
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h64 h78 h79 h91 h96 h104 h106 h109 h112 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s34953 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R (R Z7839 u64 64) u104 104),(R u1 Z4 1)⟩,⟨(R u68 Z1002 68),(R Z4872 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),(R Z6792 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2743 117),Z7296,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3858,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1158,(R (R Z5001 u15 15) u79 79),Z1158,Z1158⟩,⟨(R Z2028 u104 104),Z6902,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2908 u104 104),(R Z7433 u64 64),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4104 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1331,Z5659,Z1331,Z1331⟩,⟨Z2242,Z7059,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7629 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4590 u109 109),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6660 u104 104),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7165,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3382,(R Z7731 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1053 117),(R (R Z4905 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1900 117),(R Z6829 u30 30),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2783 117),Z7334,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3882,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1182,(R (R (R Z5033 u15 15) u79 79) u109 109),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6940 u104 104),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2935 121),(R Z7451 u30 30),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4154,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1381 91),(R Z5829 u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z7078,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R Z3207 u122 122),(R Z7650 u30 30),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z758,Z4722,Z758,Z758⟩,⟨(R u32 Z1623 32),Z6727,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2647,Z7194,Z2647,Z2647⟩,⟨Z3430,(R (R Z7757 u30 30) u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3739,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1103,(R (R (R Z4929 u15 15) u79 79) u109 109),Z1103,Z1103⟩,⟨Z1949,Z6852,Z1949,Z1949⟩,⟨(R u53 Z2821 53),(R Z7359 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4018 u78 78) u109 109),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1224,(R Z5065 u109 109),Z1224,Z1224⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6991 u64 64),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u57 Z3013 57),Z7472,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4243,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u32 Z1413 32),Z6252,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z7117 u64 64),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3258,Z7682,Z3258,Z3258⟩⟩,⟨⟨(R Z890 u50 50),(R Z4754 u78 78),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R Z1706 u113 113),(R Z6747 u64 64),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R Z2690 u50 50),Z7243,(R Z2690 u50 50),(R Z2690 u50 50)⟩,⟨Z3501,Z7788,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3803,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1124,(R (R Z4967 u15 15) u79 79),Z1124,Z1124⟩,⟨Z1984,Z6878,Z1984,Z1984⟩,⟨Z2875,(R Z7391 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4068 u15 15) u79 79),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1279 121),Z5259,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,(R Z7033 u64 64),Z2223,Z2223⟩,⟨(R Z3078 u64 64),(R Z7500 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4477,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1476,Z6392,Z1476,Z1476⟩,⟨(R u112 Z2481 112),Z7140,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3327,Z7703,Z3327,Z3327⟩⟩,⟨⟨Z956,(R Z4825 u78 78),Z956,Z956⟩,⟨Z1787,(R Z6773 u104 104),Z1787,Z1787⟩,⟨(R u53 Z2721 53),(R Z7272 u104 104),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3570,(R Z7814 u64 64),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R Z7845 u64 64),(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),(R (R Z4878 u78 78) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),Z6809,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),(R Z7301 u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3864,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1164,(R (R Z5008 u15 15) u79 79),Z1164,Z1164⟩,⟨Z2040,(R Z6916 u64 64),Z2040,Z2040⟩,⟨(R u57 Z2914 57),(R Z7438 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4110 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1339 u122 122),Z5704,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2264 u42 42) u48 48),Z7064,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7637 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z654,Z4610,Z654,Z654⟩,⟨(R u32 Z1557 32),Z6692,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u114 Z2605 114),(R Z7169 u64 64),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3388,(R Z7738 u30 30),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),(R (R Z4912 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1913 117),Z6835,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2787 117),(R Z7342 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z228,Z3886,Z228,Z228⟩,⟨(R u32 Z1187 32),(R (R Z5048 u15 15) u79 79),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2125 121),(R Z6945 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2941 121),Z7457,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z461,Z4175,Z461,Z461⟩,⟨(R u91 Z1387 91),Z5968,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2316,Z7083,Z2316,Z2316⟩,⟨(R Z3233 u64 64),Z7656,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z4734 u15 15) u78 78) u79 79),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R u32 Z1631 32) u64 64),Z6732,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2659,Z7199,Z2659,Z2659⟩,⟨Z3451,(R (R Z7762 u30 30) u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3746,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1108,(R (R Z4935 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1969,Z6859,Z1969,Z1969⟩,⟨(R u117 Z2835 117),Z7367,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z281,(R Z4042 u78 78),Z281,Z281⟩,⟨(R Z1232 u96 96),Z5072,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2189,(R (R Z7000 u30 30) u64 64),Z2189,Z2189⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7476 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4294,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1424 91),Z6280,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,Z7123,Z2401,Z2401⟩,⟨Z3263,(R Z7687 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z901,(R Z4785 u78 78),Z901,Z901⟩,⟨(R (R Z1738 u42 42) u50 50),(R Z6754 u30 30),(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨(R u114 Z2696 114),(R Z7249 u30 30),(R u114 Z2696 114),(R u114 Z2696 114)⟩,⟨Z3517,(R Z7795 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3826,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1128,(R (R Z4974 u15 15) u79 79),Z1128,Z1128⟩,⟨Z2000,Z6885,Z2000,Z2000⟩,⟨(R Z2883 u64 64),(R Z7396 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4078 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1310 u30 30),Z5281,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2228,Z7042,Z2228,Z2228⟩,⟨Z3087,Z7518,Z3087,Z3087⟩⟩,⟨⟨(R u68 Z587 68),Z4497,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1495,(R Z6456 u30 30),Z1495,Z1495⟩,⟨(R u112 Z2487 112),Z7148,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3341,Z7713,Z3341,Z3341⟩⟩,⟨⟨Z970,(R Z4845 u78 78),Z970,Z970⟩,⟨Z1805,(R Z6778 u64 64),Z1805,Z1805⟩,⟨(R u53 Z2725 53),(R Z7280 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3591,(R Z7820 u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,(R Z7851 u64 64),(R u1 Z13 1)⟩,⟨(R u68 Z1016 68),(R (R Z4882 u78 78) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),(R Z6819 u30 30),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),Z7305,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3874,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1172,(R (R (R Z5021 u15 15) u79 79) u109 109),Z1172,Z1172⟩,⟨(R Z2052 u48 48),Z6923,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2919 57),(R Z7443 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4115 u15 15) u79 79),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1372 91),Z5723,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2268 u42 42) u48 48),Z7070,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7642 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z661,(R Z4634 u109 109),Z661,Z661⟩,⟨(R u91 Z1590 91),Z6715,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z7176,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,⟨Z3415,(R Z7744 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3727,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),(R (R Z4918 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1931,(R Z6840 u30 30),Z1931,Z1931⟩,⟨(R u53 Z2807 53),Z7348,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z249,(R (R (R Z3973 u15 15) u78 78) u79 79),Z249,Z249⟩,⟨(R u32 Z1200 32),(R (R Z5052 u15 15) u79 79),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 Z2167 106),Z6971,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2950 57),(R Z7462 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4187,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1391 91),Z6088,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2321,(R Z7106 u64 64),Z2321,Z2321⟩,⟨Z3242,Z7663,Z3242,Z3242⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),(R Z6738 u30 30),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2665 u113 113),Z7212,(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3471,(R Z7766 u30 30),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3756,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1115,(R (R Z4941 u15 15) u79 79),Z1115,Z1115⟩,⟨(R Z1973 u104 104),Z6866,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2845 117),Z7379,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4053 u15 15) u79 79),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u57 Z1242 57),Z5136,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,Z7017,Z2196,Z2196⟩,⟨(R u121 Z3039 121),Z7481,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4386,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1447,(R Z6312 u30 30),Z1447,Z1447⟩,⟨Z2418,(R Z7127 u64 64),Z2418,Z2418⟩,⟨(R u112 Z3296 112),(R Z7694 u30 30),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨Z917,(R Z4795 u78 78),Z917,Z917⟩,⟨(R u106 Z1749 106),Z6762,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u114 Z2703 114),(R Z7253 u30 30),(R u114 Z2703 114),(R u114 Z2703 114)⟩,⟨Z3531,(R Z7802 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3830,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1134,(R (R Z4978 u15 15) u79 79),Z1134,Z1134⟩,⟨Z2018,Z6890,Z2018,Z2018⟩,⟨Z2892,Z7419,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4086 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1315,Z5369,Z1315,Z1315⟩,⟨Z2234,Z7048,Z2234,Z2234⟩,⟨Z3097,(R Z7563 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z595,Z4502,Z595,Z595⟩,⟨Z1499,(R Z6509 u104 104),Z1499,Z1499⟩,⟨(R u112 Z2496 112),Z7156,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3355,(R Z7719 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z980 4),(R Z4850 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1815,Z6784,Z1815,Z1815⟩,⟨(R u53 Z2731 53),(R Z7286 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3596,(R Z7829 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1038 53),(R Z4901 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,Z6825,Z1871,Z1871⟩,⟨(R u53 Z2763 53),Z7328,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3878,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1178,(R (R Z5027 u15 15) u79 79),Z1178,Z1178⟩,⟨Z2083,Z6934,Z2083,Z2083⟩,⟨(R u57 Z2926 57),(R (R Z7447 u30 30) u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4119 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1376 91),(R Z5793 u109 109),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u112 Z2274 112),Z7074,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3200,(R (R Z7646 u30 30) u104 104),Z3200,Z3200⟩⟩,⟨⟨Z670,(R Z4646 u109 109),Z670,Z670⟩,⟨(R (R Z1603 u79 79) u96 96),Z6720,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2635,Z7185,Z2635,Z2635⟩,⟨Z3424,(R Z7751 u30 30),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3733,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1097 u30 30),(R (R Z4923 u15 15) u79 79),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1942,(R Z6845 u30 30),Z1942,Z1942⟩,⟨(R u53 Z2817 53),(R Z7354 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z257,(R Z3977 u78 78),Z257,Z257⟩,⟨Z1212,(R (R Z5056 u15 15) u79 79),Z1212,Z1212⟩,⟨(R u106 Z2175 106),(R Z6981 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3001 57),(R Z7468 u104 104),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z493,(R Z4222 u109 109),Z493,Z493⟩,⟨(R u32 Z1406 32),Z6156,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2358,(R Z7112 u104 104),Z2358,Z2358⟩,⟨Z3246,(R Z7674 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R Z859 u113 113),(R (R (R Z4747 u15 15) u78 78) u79 79),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u65 Z1694 65),(R Z6742 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2674,Z7235,Z2674,Z2674⟩,⟨Z3489,(R Z7783 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3787,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1119,(R (R Z4948 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1977,(R (R Z6873 u64 64) u104 104),Z1977,Z1977⟩,⟨Z2857,(R Z7385 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4057 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1271 121),Z5189,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2215,(R (R Z7026 u64 64) u104 104),Z2215,Z2215⟩,⟨Z3072,(R Z7485 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z564 4),Z4411,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1472 u30 30),Z6344,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 Z2433 112),(R Z7134 u30 30),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u112 Z3304 112),(R Z7699 u104 104),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u91 Z948 91),(R Z4817 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1770,Z6768,Z1770,Z1770⟩,⟨(R u114 Z2707 114),Z7261,(R u114 Z2707 114),(R u114 Z2707 114)⟩,⟨Z3546,(R Z7806 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3835,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1151,(R (R Z4997 u15 15) u79 79),Z1151,Z1151⟩,⟨(R Z2024 u104 104),Z6898,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2900,(R Z7428 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4091 u15 15) u79 79) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1322,Z5539,Z1322,Z1322⟩,⟨Z2238,Z7053,Z2238,Z2238⟩,⟨(R Z3101 u122 122),(R Z7588 u30 30),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z621 u15 15),Z4534,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1544,(R Z6560 u30 30),Z1544,Z1544⟩,⟨(R u112 Z2503 112),(R Z7161 u104 104),(R u112 Z2503 112),(R u112 Z2503 112)⟩,⟨Z3373,(R Z7726 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z987 4),(R Z4856 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),Z6788,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),Z7290,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3615,(R Z7835 u104 104),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R (R Z7841 u64 64) u104 104),(R u1 Z5 1)⟩,⟨(R u68 Z1004 68),(R Z4873 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),Z6794,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),(R Z7297 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3859,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1161,(R (R Z5003 u15 15) u79 79),Z1161,Z1161⟩,⟨Z2031,Z6910,Z2031,Z2031⟩,⟨(R Z2909 u104 104),(R Z7434 u30 30),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4106 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1336 u122 122),Z5661,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2250,Z7061,Z2250,Z2250⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7633 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4602,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6664 u104 104),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u114 Z2598 114),(R Z7166 u64 64),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3384,(R Z7732 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3690,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1056 117),(R (R Z4907 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1903 117),Z6830,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7337 u104 104),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3883,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1183,(R (R (R Z5034 u15 15) u79 79) u109 109),Z1183,Z1183⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6942,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2937 121),(R (R Z7452 u30 30) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4170,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1384 91),(R Z5833 u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u106 Z2284 106),Z7079,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3209 u122 122),(R (R Z7651 u30 30) u64 64),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u32 Z770 32),Z4725,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6728,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2648,(R Z7196 u104 104),Z2648,Z2648⟩,⟨Z3441,(R (R (R Z7758 u30 30) u64 64) u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3741,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1104,(R (R Z4932 u15 15) u79 79),Z1104,Z1104⟩,⟨Z1957,Z6853,Z1957,Z1957⟩,⟨(R u53 Z2822 53),(R Z7360 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z277,(R Z4033 u78 78),Z277,Z277⟩,⟨(R Z1229 u96 96),Z5068,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6992 u30 30),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u121 Z3026 121),(R Z7473 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4246,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1418 u27 27),(R Z6256 u30 30),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z7118 u30 30),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3259,Z7683,Z3259,Z3259⟩⟩,⟨⟨Z895,(R (R Z4760 u78 78) u109 109),Z895,Z895⟩,⟨Z1712,Z6748,Z1712,Z1712⟩,⟨(R u114 Z2693 114),Z7244,(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3503,(R Z7790 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3806,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1125,(R (R Z4968 u15 15) u79 79),Z1125,Z1125⟩,⟨Z1986,(R Z6880 u64 64),Z1986,Z1986⟩,⟨Z2878,Z7392,Z2878,Z2878⟩⟩,⟨⟨Z334,(R (R Z4073 u15 15) u79 79),Z334,Z334⟩,⟨(R u121 Z1280 121),(R Z5260 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R Z7035 u64 64),Z2224,Z2224⟩,⟨Z3083,(R Z7502 u30 30),Z3083,Z3083⟩⟩,⟨⟨(R u68 Z581 68),Z4478,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1479,(R Z6425 u104 104),Z1479,Z1479⟩,⟨(R u112 Z2483 112),Z7141,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3331,(R Z7704 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u91 Z958 91),(R Z4838 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1790,Z6774,Z1790,Z1790⟩,⟨(R u53 Z2722 53),Z7274,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3586,(R Z7816 u64 64),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R Z7847 u64 64),(R u1 Z9 1)⟩,⟨(R u68 Z1012 68),(R (R Z4879 u78 78) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),Z6814,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7302,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3866,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1165,(R (R Z5009 u15 15) u79 79),Z1165,Z1165⟩,⟨Z2042,Z6919,Z2042,Z2042⟩,⟨(R u57 Z2916 57),Z7439,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4112 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1340 u122 122),Z5706,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2265 u42 42) u48 48),Z7065,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3158,Z7638,Z3158,Z3158⟩⟩,⟨⟨Z656,Z4614,Z656,Z656⟩,⟨(R u32 Z1562 32),(R Z6700 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z7170,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,⟨Z3390,(R (R Z7740 u30 30) u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4913 u15 15) u79 79) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1919 u109 109),Z6836,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2788 117),(R Z7343 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z237,(R (R Z3898 u15 15) u79 79),Z237,Z237⟩,⟨(R u32 Z1191 32),(R (R Z5049 u15 15) u79 79),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 Z2163 106),(R Z6961 u30 30),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2944 121),Z7458,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4177,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1388 91),(R Z5992 u30 30),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2318,Z7091,Z2318,Z2318⟩,⟨(R Z3234 u64 64),Z7657,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z6733,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R Z2660 u113 113),Z7200,(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3456,(R Z7763 u30 30),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3749,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1110,(R (R Z4936 u15 15) u79 79),Z1110,Z1110⟩,⟨Z1970,Z6860,Z1970,Z1970⟩,⟨(R u117 Z2836 117),(R Z7369 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4046 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1233 u96 96),Z5084,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2190,Z7005,Z2190,Z2190⟩,⟨(R u121 Z3036 121),(R Z7477 u104 104),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4298,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1429 91),Z6284,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2412,Z7124,Z2412,Z2412⟩,⟨Z3291,(R Z7688 u30 30),Z3291,Z3291⟩⟩,⟨⟨(R u114 Z903 114),(R Z4787 u78 78),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u106 Z1743 106),Z6757,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2697,(R Z7250 u30 30),Z2697,Z2697⟩,⟨Z3527,(R Z7796 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3827,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1129,(R (R Z4975 u15 15) u79 79),Z1129,Z1129⟩,⟨Z2003,Z6886,Z2003,Z2003⟩,⟨(R Z2884 u64 64),(R Z7397 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4079 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1311 u30 30),(R Z5288 u109 109),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2230,(R Z7043 u30 30),Z2230,Z2230⟩,⟨Z3088,(R Z7521 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z589 68),Z4498,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1496,Z6480,Z1496,Z1496⟩,⟨(R u112 Z2490 112),(R Z7152 u104 104),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3351,Z7714,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z973 4),(R Z4846 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1808,Z6781,Z1808,Z1808⟩,⟨(R u53 Z2726 53),(R Z7281 u104 104),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3593,(R (R Z7822 u64 64) u104 104),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R Z7852 u64 64),(R u1 Z14 1)⟩,⟨Z1023,(R Z4896 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1859 68),Z6821,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),(R Z7306 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3875,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1174,(R (R Z5024 u15 15) u79 79),Z1174,Z1174⟩,⟨(R Z2054 u48 48),Z6928,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z2920 57),(R Z7444 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4116 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1373 91),(R Z5729 u109 109),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z7071,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7643 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z663,(R Z4637 u109 109),Z663,Z663⟩,⟨(R u91 Z1592 91),Z6716,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2613,(R Z7182 u104 104),Z2613,Z2613⟩,⟨Z3417,(R Z7745 u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,(R (R Z4919 u15 15) u79 79),Z1070,Z1070⟩,⟨Z1935,(R (R Z6842 u30 30) u104 104),Z1935,Z1935⟩,⟨(R u53 Z2808 53),Z7349,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z250,(R (R (R Z3974 u15 15) u78 78) u79 79),Z250,Z250⟩,⟨(R u32 Z1202 32),(R (R Z5053 u15 15) u79 79),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u106 Z2169 106),(R Z6972 u30 30),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2953 57),Z7463,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4206,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1392 91),(R Z6100 u64 64),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2348,Z7107,Z2348,Z2348⟩,⟨Z3243,(R Z7666 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1674 1),Z6739,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2666,Z7224,Z2666,Z2666⟩,⟨Z3472,(R (R Z7767 u30 30) u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3757,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1116,(R (R Z4943 u15 15) u79 79),Z1116,Z1116⟩,⟨(R Z1974 u104 104),(R Z6868 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2846 117),Z7380,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z311,(R (R Z4054 u15 15) u79 79),Z311,Z311⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5161,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2198,Z7018,Z2198,Z2198⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7482 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4406,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1469 u30 30),(R Z6328 u104 104),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2425 u15 15) u48 48),(R (R Z7131 u30 30) u104 104),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨(R u112 Z3298 112),(R (R Z7696 u30 30) u64 64),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4797 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u114 (R u106 Z1752 106) 114),(R Z6763 u64 64),(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R u114 Z2704 114),(R Z7254 u30 30),(R u114 Z2704 114),(R u114 Z2704 114)⟩,⟨Z3533,(R Z7803 u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3831,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1135,(R (R Z4991 u15 15) u79 79),Z1135,Z1135⟩,⟨Z2021,(R Z6891 u30 30),Z2021,Z2021⟩,⟨Z2894,(R Z7422 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4088 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1317,Z5387,Z1317,Z1317⟩,⟨Z2235,Z7049,Z2235,Z2235⟩,⟨Z3098,(R Z7568 u30 30),Z3098,Z3098⟩⟩,⟨⟨Z599,Z4506,Z599,Z599⟩,⟨Z1531,Z6520,Z1531,Z1531⟩,⟨(R u112 Z2499 112),(R Z7157 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3357,(R (R Z7722 u64 64) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4851 u78 78) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1816,Z6785,Z1816,Z1816⟩,⟨(R u53 Z2732 53),Z7287,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3611,(R Z7831 u64 64),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1041 53),(R Z4902 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1874 53),Z6826,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7331 u64 64),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3879,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1179,(R (R Z5028 u15 15) u79 79),Z1179,Z1179⟩,⟨(R u57 Z2095 57),Z6935,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),(R Z7448 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4120 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1377 91),(R Z5794 u109 109),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u112 Z2275 112),Z7075,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3204,(R Z7647 u30 30),Z3204,Z3204⟩⟩,⟨⟨(R Z675 u30 30),Z4694,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u32 Z1611 32),(R Z6721 u30 30),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2639,(R Z7187 u64 64),Z2639,Z2639⟩,⟨Z3425,(R (R Z7753 u30 30) u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3735,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1098 u30 30),(R (R Z4925 u15 15) u79 79),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1945,(R (R Z6847 u30 30) u64 64),Z1945,Z1945⟩,⟨(R u53 Z2818 53),(R (R Z7356 u30 30) u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z264,(R Z3985 u78 78),Z264,Z264⟩,⟨Z1215,Z5057,Z1215,Z1215⟩,⟨(R u106 Z2177 106),Z6983,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3002 57),Z7469,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4234,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u32 Z1407 32),(R Z6168 u64 64),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2368,Z7113,Z2368,Z2368⟩,⟨Z3247,(R (R Z7677 u64 64) u104 104),Z3247,Z3247⟩⟩,⟨⟨Z864,(R (R (R Z4748 u15 15) u78 78) u79 79),Z864,Z864⟩,⟨(R u65 Z1698 65),Z6743,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2675,(R Z7237 u64 64),Z2675,Z2675⟩,⟨Z3493,(R Z7784 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3789,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1120,(R (R Z4949 u15 15) u79 79),Z1120,Z1120⟩,⟨Z1978,Z6874,Z1978,Z1978⟩,⟨Z2859,(R (R Z7387 u64 64) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4058 u15 15) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5231,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2219,Z7027,Z2219,Z2219⟩,⟨(R Z3073 u64 64),Z7486,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4414,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1473,(R Z6348 u64 64),Z1473,Z1473⟩,⟨(R u112 Z2435 112),(R Z7135 u30 30),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u112 Z3307 112),Z7700,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨Z950,(R (R Z4818 u78 78) u109 109),Z950,Z950⟩,⟨Z1771,(R Z6769 u30 30),Z1771,Z1771⟩,⟨Z2709,Z7262,Z2709,Z2709⟩,⟨Z3550,(R (R Z7807 u64 64) u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3837,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1153,(R (R Z4998 u15 15) u79 79),Z1153,Z1153⟩,⟨(R Z2025 u104 104),Z6899,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2903,Z7429,Z2903,Z2903⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4092 u15 15) u79 79) u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1325,Z5582,Z1325,Z1325⟩,⟨Z2239,Z7056,Z2239,Z2239⟩,⟨(R Z3102 u122 122),(R (R Z7596 u30 30) u64 64),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R Z625 u15 15),Z4538,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z6568 u30 30) u64 64),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 (R Z2504 u104 104) 112),(R (R Z7162 u64 64) u104 104),(R u112 (R Z2504 u104 104) 112),(R u112 (R Z2504 u104 104) 112)⟩,⟨Z3375,Z7727,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z989 4),(R Z4857 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),Z6789,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2739 117),(R Z7291 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3617,(R (R Z7836 u64 64) u104 104),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,(R (R Z7842 u64 64) u104 104),(R u1 Z6 1)⟩,⟨(R u68 Z1006 68),(R Z4874 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),Z6798,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),Z7298,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3860,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1162,(R (R (R Z5004 u15 15) u79 79) u109 109),Z1162,Z1162⟩,⟨Z2033,Z6913,Z2033,Z2033⟩,⟨(R Z2910 u104 104),Z7435,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4108 u15 15) u79 79),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R Z1337 u122 122),Z5678,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2252,(R Z7062 u104 104),Z2252,Z2252⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7634,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4606,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1553,(R (R Z6672 u64 64) u104 104),Z1553,Z1553⟩,⟨(R u114 Z2599 114),Z7167,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3385,(R (R Z7735 u30 30) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1058 117),(R (R Z4909 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1907 117),(R Z6833 u104 104),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7339,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3884,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1184 32),(R (R (R Z5035 u15 15) u79 79) u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6943,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2938 121),(R Z7455 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z436,Z4171,Z436,Z436⟩,⟨(R u91 Z1385 91),(R Z5836 u109 109),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2299,Z7080,Z2299,Z2299⟩,⟨Z3211,(R Z7654 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u32 Z772 32),Z4727,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z6730 u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2649,Z7197,Z2649,Z2649⟩,⟨Z3443,(R Z7759 u30 30),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3742,Z88,Z88⟩,⟨Z1105,(R (R Z4933 u15 15) u79 79),Z1105,Z1105⟩,⟨Z1959,(R Z6855 u64 64),Z1959,Z1959⟩,⟨(R u117 Z2833 117),(R (R Z7361 u30 30) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4035 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1230 u96 96),Z5070,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6997 u30 30),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u121 Z3027 121),(R Z7474 u104 104),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4250,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1422 91),Z6264,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 Z2388 112),Z7119,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3260,(R Z7684 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u114 Z897 114),(R (R Z4776 u78 78) u109 109),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1734 u42 42),Z6749,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u114 Z2694 114),Z7245,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3505,Z7791,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3809,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1126,(R (R Z4970 u15 15) u79 79),Z1126,Z1126⟩,⟨Z1995,(R Z6882 u64 64),Z1995,Z1995⟩,⟨(R Z2880 u64 64),Z7393,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4076 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,Z5263,Z1288,Z1288⟩,⟨Z2225,(R Z7036 u64 64),Z2225,Z2225⟩,⟨Z3084,Z7508,Z3084,Z3084⟩⟩,⟨⟨(R u68 Z583 68),(R Z4482 u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1481,Z6436,Z1481,Z1481⟩,⟨(R u112 Z2484 112),Z7142,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3337,Z7708,Z3337,Z3337⟩⟩,⟨⟨(R u91 Z961 91),(R Z4840 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1796,Z6775,Z1796,Z1796⟩,⟨(R u53 Z2723 53),Z7275,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3587,(R Z7818 u104 104),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3644,Z7849,(R u1 Z11 1)⟩,⟨(R u68 Z1013 68),(R (R Z4880 u78 78) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),(R Z6817 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,Z7303,Z2753,Z2753⟩⟩,⟨⟨Z175,Z3868,Z175,Z175⟩,⟨Z1167,(R (R Z5010 u15 15) u79 79),Z1167,Z1167⟩,⟨Z2046,Z6921,Z2046,Z2046⟩,⟨(R u57 Z2917 57),Z7440,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4113 u15 15) u79 79),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1368 91),Z5721,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2266 u42 42),Z7066,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3179 u64 64),Z7639,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z657,Z4617,Z657,Z657⟩,⟨Z1568,(R Z6708 u64 64),Z1568,Z1568⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),(R Z7171 u64 64),(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,⟨Z3412,(R (R Z7742 u30 30) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),(R (R Z4916 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1924,(R Z6838 u64 64),Z1924,Z1924⟩,⟨(R u117 Z2789 117),Z7344,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z242,Z3955,Z242,Z242⟩,⟨(R u32 Z1193 32),(R (R Z5050 u15 15) u79 79),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u106 Z2164 106),(R Z6965 u104 104),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),(R Z7460 u64 64),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨(R Z464 u42 42),Z4182,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1389 91),Z6016,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2319,Z7095,Z2319,Z2319⟩,⟨(R Z3235 u64 64),(R Z7659 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,Z6736,Z1659,Z1659⟩,⟨(R Z2661 u113 113),(R Z7201 u64 64),(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3469,(R Z7764 u30 30),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3750,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1113,(R (R Z4938 u15 15) u79 79),Z1113,Z1113⟩,⟨(R Z1971 u104 104),(R Z6862 u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2843 117),Z7373,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4050 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1234 u96 96),Z5134,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2191,(R Z7008 u64 64),Z2191,Z2191⟩,⟨(R u121 Z3037 121),(R (R Z7478 u64 64) u104 104),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4301,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1430 91),(R Z6292 u64 64),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2413,Z7125,Z2413,Z2413⟩,⟨(R u112 Z3293 112),(R (R Z7691 u30 30) u104 104),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u114 Z908 114),(R Z4790 u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u114 Z1744 114),Z6760,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2698,(R (R Z7251 u30 30) u104 104),Z2698,Z2698⟩,⟨Z3528,(R Z7797 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3828,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1130,(R (R Z4976 u15 15) u79 79),Z1130,Z1130⟩,⟨Z2014,Z6888,Z2014,Z2014⟩,⟨(R Z2885 u64 64),(R Z7401 u30 30),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4080 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1313 u30 30),Z5308,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2232,Z7044,Z2232,Z2232⟩,⟨Z3095,(R (R Z7525 u30 30) u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u68 Z590 68),Z4499,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1497,(R Z6489 u64 64),Z1497,Z1497⟩,⟨(R u112 Z2492 112),Z7154,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3352,Z7715,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z976 4),(R Z4847 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1813,Z6782,Z1813,Z1813⟩,⟨(R u53 Z2728 53),(R (R Z7282 u64 64) u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3594,Z7823,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3671,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),(R Z4899 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1860 68),(R Z6823 u104 104),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),Z7316,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3876,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1176,(R (R Z5025 u15 15) u79 79),Z1176,Z1176⟩,⟨(R Z2055 u48 48),Z6929,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2921 57),(R Z7445 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4117 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1374 91),(R Z5730 u109 109),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2271 106),(R Z7072 u30 30),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3183 u30 30),(R Z7644 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z665,(R Z4638 u109 109),Z665,Z665⟩,⟨Z1594,Z6718,Z1594,Z1594⟩,⟨Z2623,Z7183,Z2623,Z2623⟩,⟨Z3420,(R (R Z7747 u30 30) u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3730,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,(R (R Z4920 u15 15) u79 79),Z1076,Z1076⟩,⟨Z1937,(R Z6843 u30 30),Z1937,Z1937⟩,⟨(R u53 Z2809 53),Z7350,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z251,(R (R (R Z3975 u15 15) u78 78) u79 79),Z251,Z251⟩,⟨Z1205,(R (R Z5054 u15 15) u79 79),Z1205,Z1205⟩,⟨(R u106 Z2171 106),(R Z6976 u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2999,Z7464,Z2999,Z2999⟩⟩,⟨⟨(R u106 Z482 106),Z4210,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1393 91),Z6121,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2356,(R Z7108 u30 30),Z2356,Z2356⟩,⟨Z3244,Z7670,Z3244,Z3244⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4743 u15 15) u78 78) u79 79) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z6740,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2671,(R Z7228 u30 30),Z2671,Z2671⟩,⟨Z3475,(R (R Z7768 u30 30) u64 64),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3763,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1117,(R (R (R Z4944 u15 15) u79 79) u109 109),Z1117,Z1117⟩,⟨Z1975,(R Z6870 u104 104),Z1975,Z1975⟩,⟨(R u117 Z2847 117),(R Z7382 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z317,(R (R Z4055 u15 15) u79 79),Z317,Z317⟩,⟨(R u121 Z1268 121),(R Z5168 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,(R Z7021 u64 64),Z2207,Z2207⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7483,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4409,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1470 u30 30),Z6336,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z7132 u30 30),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3301,Z7697,Z3301,Z3301⟩⟩,⟨⟨(R Z941 u27 27),(R Z4798 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u114 (R u106 Z1755 106) 114),Z6764,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R u114 Z2705 114),(R Z7255 u30 30),(R u114 Z2705 114),(R u114 Z2705 114)⟩,⟨Z3534,(R Z7804 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3832,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1137,(R (R Z4993 u15 15) u79 79),Z1137,Z1137⟩,⟨Z2022,Z6892,Z2022,Z2022⟩,⟨Z2896,Z7423,Z2896,Z2896⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4089 u15 15) u79 79) u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1319,(R Z5394 u109 109),Z1319,Z1319⟩,⟨Z2236,Z7051,Z2236,Z2236⟩,⟨(R Z3099 u122 122),(R Z7577 u64 64),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z608,Z4509,Z608,Z608⟩,⟨Z1533,Z6524,Z1533,Z1533⟩,⟨(R u112 (R Z2501 u104 104) 112),(R Z7159 u104 104),(R u112 (R Z2501 u104 104) 112),(R u112 (R Z2501 u104 104) 112)⟩,⟨Z3359,Z7723,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z984 4),(R Z4854 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1817,Z6786,Z1817,Z1817⟩,⟨(R u53 Z2735 53),Z7288,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3613,(R Z7832 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1043 53),(R Z4903 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1879 53),Z6827,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2781 117),Z7332,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3880,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1180,(R (R (R Z5031 u15 15) u79 79) u109 109),Z1180,Z1180⟩,⟨(R u57 Z2100 57),(R Z6936 u30 30),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2928 57),(R Z7449 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4122,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1378 91),Z5812,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z7076 u104 104),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R Z3205 u122 122),(R Z7648 u30 30),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R Z676 u30 30),Z4702,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u32 Z1612 32),Z6722,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2645,Z7191,Z2645,Z2645⟩,⟨Z3427,(R (R Z7755 u30 30) u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3737,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1100 u30 30),(R (R Z4926 u15 15) u79 79),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1947,(R Z6850 u104 104),Z1947,Z1947⟩,⟨(R u53 Z2819 53),(R Z7357 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z270,(R Z4001 u78 78),Z270,Z270⟩,⟨Z1218,Z5059,Z1218,Z1218⟩,⟨(R u106 Z2180 106),(R Z6986 u104 104),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3010 57),Z7470,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4238,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1409,Z6224,Z1409,Z1409⟩,⟨(R (R Z2370 u42 42) u48 48),Z7114,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3256,Z7678,Z3256,Z3256⟩⟩,⟨⟨Z885,(R (R (R Z4749 u15 15) u78 78) u79 79),Z885,Z885⟩,⟨(R u65 Z1700 65),Z6744,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2683,Z7241,Z2683,Z2683⟩,⟨Z3495,(R (R Z7786 u64 64) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3794,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1122,(R (R Z4950 u15 15) u79 79),Z1122,Z1122⟩,⟨Z1981,Z6875,Z1981,Z1981⟩,⟨Z2869,Z7388,Z2869,Z2869⟩⟩,⟨⟨Z330,(R (R Z4065 u15 15) u79 79),Z330,Z330⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5233,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2221,(R Z7030 u64 64),Z2221,Z2221⟩,⟨(R Z3074 u64 64),(R Z7487 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4469,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1474,(R Z6377 u104 104),Z1474,Z1474⟩,⟨Z2444,(R (R Z7136 u30 30) u64 64),Z2444,Z2444⟩,⟨(R Z3312 u96 96),Z7701,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R u91 Z952 91),(R Z4823 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1776,Z6771,Z1776,Z1776⟩,⟨Z2710,Z7269,Z2710,Z2710⟩,⟨Z3564,Z7810,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3841,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1156,(R (R Z4999 u15 15) u79 79),Z1156,Z1156⟩,⟨(R Z2026 u104 104),(R Z6900 u64 64),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R Z2906 u104 104),Z7430,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4101 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1326,Z5583,Z1326,Z1326⟩,⟨Z2240,Z7057,Z2240,Z2240⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7604 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4546,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R Z1548 u96 96),(R Z6577 u104 104),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 (R Z2505 u104 104) 112),Z7163,(R u112 (R Z2505 u104 104) 112),(R u112 (R Z2505 u104 104) 112)⟩,⟨Z3376,Z7728,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z990 4),(R Z4858 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),Z6790,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),(R Z7292 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3619,(R Z7837 u104 104),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,Z7843,(R u1 Z7 1)⟩,⟨(R u68 Z1008 68),(R Z4875 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),Z6802,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2749 117),Z7299,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3861,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1163,(R (R Z5007 u15 15) u79 79),Z1163,Z1163⟩,⟨Z2036,Z6914,Z2036,Z2036⟩,⟨(R Z2911 u104 104),Z7437,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z387,(R (R Z4109 u15 15) u79 79),Z387,Z387⟩,⟨(R Z1338 u122 122),(R Z5684 u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2263 u42 42) u48 48),Z7063,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7635,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z653,Z4609,Z653,Z653⟩,⟨(R u32 Z1555 32),Z6680,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u114 Z2602 114),Z7168,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3386,(R Z7737 u30 30),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),(R (R Z4910 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1909 117),Z6834,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7340,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨Z225,Z3885,Z225,Z225⟩,⟨Z1186,(R (R Z5047 u15 15) u79 79),Z1186,Z1186⟩,⟨(R u121 Z2123 121),Z6944,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),Z7456,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z440,Z4174,Z440,Z440⟩,⟨(R u91 Z1386 91),(R Z5837 u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2310,(R Z7081 u64 64),Z2310,Z2310⟩,⟨(R Z3232 u64 64),Z7655,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R (R Z4733 u15 15) u78 78) u79 79),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6731,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2658,Z7198,Z2658,Z2658⟩,⟨Z3445,(R Z7760 u30 30),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3745,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1107,(R (R Z4934 u15 15) u79 79),Z1107,Z1107⟩,⟨Z1968,Z6856,Z1968,Z1968⟩,⟨(R u117 Z2834 117),Z7366,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4037 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1231,Z5071,Z1231,Z1231⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6999 u30 30),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u121 Z3028 121),(R Z7475 u104 104),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z546,Z4278,Z546,Z546⟩,⟨(R u91 Z1423 91),(R Z6272 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u106 Z2391 106),(R Z7122 u104 104),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3261,(R Z7686 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u114 Z899 114),(R Z4782 u78 78),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R (R Z1736 u42 42) u50 50),Z6753,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R u114 Z2695 114),(R Z7247 u64 64),(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3506,(R Z7793 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3823,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1127,(R (R (R Z4971 u15 15) u79 79) u109 109),Z1127,Z1127⟩,⟨Z1998,(R Z6883 u64 64),Z1998,Z1998⟩,⟨(R Z2881 u64 64),(R Z7394 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4077 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1302,(R Z5277 u109 109),Z1302,Z1302⟩,⟨Z2226,Z7038,Z2226,Z2226⟩,⟨Z3085,(R Z7511 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u68 Z586 68),Z4494,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1485,Z6440,Z1485,Z1485⟩,⟨(R u112 Z2486 112),(R Z7144 u64 64),(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3339,(R Z7711 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z966,(R (R Z4841 u78 78) u109 109),Z966,Z966⟩,⟨Z1797,Z6776,Z1797,Z1797⟩,⟨(R u53 Z2724 53),(R Z7279 u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3589,(R Z7819 u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R Z7850 u64 64),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),(R (R Z4881 u78 78) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),Z6818,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2755 53),Z7304,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3873,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1169,(R (R Z5011 u15 15) u79 79),Z1169,Z1169⟩,⟨(R Z2051 u48 48),(R Z6922 u30 30),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 Z2918 57),Z7441,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4114 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1370 91),Z5722,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2267 u48 48),(R Z7067 u64 64),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7640,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z659,(R Z4630 u109 109),Z659,Z659⟩,⟨(R (R Z1579 u15 15) u27 27),Z6713,(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z7172 u64 64),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3413,(R Z7743 u30 30),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R (R Z4917 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1928,(R Z6839 u30 30),Z1928,Z1928⟩,⟨Z2806,(R Z7347 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z248,Z3971,Z248,Z248⟩,⟨(R u32 Z1197 32),(R (R Z5051 u15 15) u79 79),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u106 Z2166 106),(R Z6970 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2947 57),Z7461,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4186,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u91 Z1390 91),(R Z6077 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2320,Z7098,Z2320,Z2320⟩,⟨Z3237,(R Z7661 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4739 u15 15) u78 78) u79 79),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1663 1),Z6737,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2663 u113 113),Z7211,(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3470,(R (R Z7765 u30 30) u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3754,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1114,(R (R Z4940 u15 15) u79 79),Z1114,Z1114⟩,⟨(R Z1972 u104 104),Z6865,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2844 117),(R Z7376 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z304,(R (R Z4052 u15 15) u79 79),Z304,Z304⟩,⟨Z1235,Z5135,Z1235,Z1235⟩,⟨Z2194,(R Z7015 u64 64),Z2194,Z2194⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7479,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4306,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1446 u96 96),Z6304,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2415,Z7126,Z2415,Z2415⟩,⟨Z3295,(R Z7693 u30 30),Z3295,Z3295⟩⟩,⟨⟨Z911,(R (R Z4791 u78 78) u109 109),Z911,Z911⟩,⟨(R u114 (R u106 Z1746 106) 114),Z6761,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨Z2699,(R Z7252 u30 30),Z2699,Z2699⟩,⟨Z3530,Z7799,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3829,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1132,(R (R Z4977 u15 15) u79 79),Z1132,Z1132⟩,⟨Z2016,Z6889,Z2016,Z2016⟩,⟨Z2890,Z7407,Z2890,Z2890⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4085 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1314 u30 30),Z5309,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2233,(R Z7047 u104 104),Z2233,Z2233⟩,⟨Z3096,(R (R Z7530 u30 30) u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u68 Z592 68),Z4501,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1498,(R Z6492 u64 64),Z1498,Z1498⟩,⟨(R u112 Z2493 112),Z7155,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3353,(R Z7718 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z978 4),(R Z4848 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1814,(R Z6783 u30 30),Z1814,Z1814⟩,⟨(R u53 Z2729 53),Z7283,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3595,Z7827,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),(R Z4900 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1864 68),Z6824,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2762 53),Z7323,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3877,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1177,(R (R Z5026 u15 15) u79 79),Z1177,Z1177⟩,⟨(R Z2056 u48 48),(R Z6931 u64 64),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2922 57),(R Z7446 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4118 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1375 91),Z5751,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2272 106),Z7073,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3199,(R Z7645 u30 30),Z3199,Z3199⟩⟩,⟨⟨Z667,(R Z4642 u109 109),Z667,Z667⟩,⟨(R u91 Z1597 91),Z6719,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2634,Z7184,Z2634,Z2634⟩,⟨Z3422,(R Z7749 u30 30),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3732,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,(R (R Z4921 u15 15) u79 79),Z1088,Z1088⟩,⟨Z1939,(R Z6844 u30 30),Z1939,Z1939⟩,⟨(R u53 Z2810 53),(R Z7352 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z254,(R (R (R Z3976 u15 15) u78 78) u79 79),Z254,Z254⟩,⟨Z1211,(R (R Z5055 u15 15) u79 79),Z1211,Z1211⟩,⟨(R u106 Z2173 106),Z6978,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3000 57),(R Z7467 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4218,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1394,(R Z6145 u104 104),Z1394,Z1394⟩,⟨Z2357,Z7109,Z2357,Z2357⟩,⟨Z3245,(R Z7672 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z6741,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2673,Z7234,Z2673,Z2673⟩,⟨Z3488,(R Z7775 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3784,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1118,(R (R Z4947 u15 15) u79 79),Z1118,Z1118⟩,⟨(R Z1976 u104 104),(R Z6871 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2848 117),(R Z7384 u104 104),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z323,(R (R Z4056 u15 15) u79 79),Z323,Z323⟩,⟨(R u121 Z1270 121),Z5188,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,(R Z7023 u104 104),Z2210,Z2210⟩,⟨Z3052,Z7484,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z563 4),Z4410,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1471 u30 30),Z6340,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2432 112),(R Z7133 u30 30),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u112 Z3302 112),Z7698,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R Z942 u27 27),(R Z4814 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1765,Z6767,Z1765,Z1765⟩,⟨(R u114 Z2706 114),(R (R Z7256 u30 30) u64 64),(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3540,(R Z7805 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3833,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1146,(R (R (R Z4994 u15 15) u79 79) u109 109),Z1146,Z1146⟩,⟨Z2023,Z6897,Z2023,Z2023⟩,⟨Z2898,(R Z7424 u30 30),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4090 u15 15) u79 79) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1320,Z5529,Z1320,Z1320⟩,⟨Z2237,(R Z7052 u64 64),Z2237,Z2237⟩,⟨(R Z3100 u122 122),(R Z7587 u64 64),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z609,Z4510,Z609,Z609⟩,⟨Z1535,(R Z6556 u30 30),Z1535,Z1535⟩,⟨(R u112 (R Z2502 u104 104) 112),(R Z7160 u104 104),(R u112 (R Z2502 u104 104) 112),(R u112 (R Z2502 u104 104) 112)⟩,⟨Z3372,Z7724,Z3372,Z3372⟩⟩,⟨⟨(R u4 Z986 4),(R Z4855 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,(R Z6787 u104 104),Z1818,Z1818⟩,⟨(R u53 Z2736 53),(R Z7289 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3614,(R Z7833 u104 104),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R (R Z4904 u15 15) u79 79),Z1044,Z1044⟩,⟨(R u53 Z1885 53),(R Z6828 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2782 117),(R Z7333 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3881,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1181,(R (R (R Z5032 u15 15) u79 79) u109 109),Z1181,Z1181⟩,⟨(R u57 Z2102 57),Z6938,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2929 57),(R Z7450 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4143,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1379 91),Z5815,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z7077,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R Z3206 u122 122),(R Z7649 u30 30),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R Z678 u30 30),Z4714,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u32 Z1614 32),(R Z6725 u104 104),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2646,(R Z7192 u30 30),Z2646,Z2646⟩,⟨Z3428,(R (R Z7756 u30 30) u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3738,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1102 u30 30),(R (R Z4928 u15 15) u79 79),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1948,Z6851,Z1948,Z1948⟩,⟨(R u53 Z2820 53),(R Z7358 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4002 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1221,Z5064,Z1221,Z1221⟩,⟨(R (R u106 Z2183 106) u122 122),Z6988,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z3011 57),Z7471,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4242,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u32 Z1412 32),Z6236,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2374 u42 42) u48 48),Z7115,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3257,(R Z7681 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R Z888 u50 50),(R (R (R Z4750 u15 15) u78 78) u79 79),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u65 Z1703 65),Z6745,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2684,(R Z7242 u104 104),Z2684,Z2684⟩,⟨Z3498,Z7787,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3801,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1123,(R (R Z4951 u15 15) u79 79),Z1123,Z1123⟩,⟨Z1982,(R Z6877 u64 64),Z1982,Z1982⟩,⟨Z2871,Z7389,Z2871,Z2871⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4067 u15 15) u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5254,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2222,Z7031,Z2222,Z2222⟩,⟨(R Z3075 u64 64),(R Z7488 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4470,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1475,Z6388,Z1475,Z1475⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z7139 u104 104),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3325,Z7702,Z3325,Z3325⟩⟩,⟨⟨(R u91 Z954 91),(R Z4824 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1782,Z6772,Z1782,Z1782⟩,⟨Z2717,(R Z7271 u64 64),Z2717,Z2717⟩,⟨Z3566,Z7812,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3854,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1157,(R (R Z5000 u15 15) u79 79),Z1157,Z1157⟩,⟨(R Z2027 u104 104),Z6901,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2907,Z7431,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4103 u15 15) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1328,(R Z5655 u109 109),Z1328,Z1328⟩,⟨Z2241,(R Z7058 u30 30),Z2241,Z2241⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7622 u64 64) u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4549,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6588,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 (R Z2506 u104 104) 112),Z7164,(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,⟨Z3380,(R Z7729 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4868 u78 78) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),Z6791,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2741 117),Z7295,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3620,(R Z7838 u104 104),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34953 ok34953)
