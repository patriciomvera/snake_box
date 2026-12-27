import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s28555 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 57349) (lf 57349)) (node (lf 10551960982613777367054) (lf 7600977371862391160848) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670172896167502018) (lf 1728560) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 827459)) (node (node (lf 79790579942186610048679940) (lf 3457359) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339370061863) (lf 864790088797028380) (lf 31339370061863) (lf 31339370061863)) (node (lf 100344827939109294114947084) (lf 127552476479496) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 128108474212521)) (node (node (lf 9961593089371192508422) (lf 878307490117713936) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130853293572238) (lf 8265006128515753967656) (lf 130853293572238) (lf 130853293572238)) (node (lf 123709085556937) (lf 8560226080294565445652) (lf 123709085556937) (lf 123709085556937)) (lf 7852679219)) (node (node (lf 117110136316053) (lf 13826023502) (lf 117110136316053) (lf 117110136316053)) (node (lf 105565532782744) (lf 113263388508236) (lf 105565532782744) (lf 105565532782744)) (node (lf 729161) (lf 134152364916786) (lf 729161) (lf 729161)) (lf 14093884496544902398014))) (node (node (node (lf 1335443) (lf 3244331) (lf 1335443) (lf 1335443)) (node (lf 15101075601) (lf 900814493675225112) (lf 15101075601) (lf 15101075601)) (node (lf 40136939708425) (lf 15570985064) (lf 40136939708425) (lf 40136939708425)) (lf 1925315)) (node (node (lf 110512261177481) (lf 3473761) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168335525) (lf 1008918473160097820) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854109071898132676) (lf 8560027917512914272268) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16846266603)) (node (node (lf 26939175854089) (lf 954870333587488792) (lf 26939175854089) (lf 26939175854089)) (node (lf 837768498751226002) (lf 17047060606) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1728659) (lf 127554355527716) (lf 1728659) (lf 1728659)) (lf 8389566517)) (node (node (lf 10671546515) (lf 954873085252239432) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078618) (lf 8265069192104676802624) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810643) (lf 130854635290686) (lf 1810643) (lf 1810643)) (lf 17047486656))) (node (node (node (lf 13221568645) (lf 3359035) (lf 13221568645) (lf 13221568645)) (node (lf 10773132748219717271556) (lf 116558433779736) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128107132035269) (lf 1099008065611399276) (lf 128107132035269) (lf 128107132035269)) (lf 16443580645)) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 1342104577679573002) (lf 7600869293167915466782) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 131405666967695) (lf 9002947933666353479692) (lf 131405666967695) (lf 131405666967695)) (lf 130307833233612)) (node (node (lf 14026940559) (lf 900827138461597726) (lf 14026940559) (lf 14026940559)) (node (lf 11363716797751741415444) (lf 7822257255745224917044) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 729159) (lf 129753513033766) (lf 729159) (lf 729159)) (lf 1040503)) (node (node (lf 101715094462601) (lf 927820693310242832) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200686117023) (lf 1062926485121818636) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389402717) (lf 8560226106682844512324) (lf 8389402717) (lf 8389402717)) (lf 3227913))) (node (node (node (lf 10134610055) (lf 3293509) (lf 10134610055) (lf 10134610055)) (node (lf 8412526037914533249156) (lf 8265096191712208519192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302231115) (lf 7231862342004387381256) (lf 5302231115) (lf 5302231115)) (lf 15638257863)) (node (node (lf 112709673787531) (lf 3473789) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062944631225090188) (lf 7822284265248361283614) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412305) (lf 8781587005880947834894) (lf 53331750412305) (lf 53331750412305)) (lf 17114718415)) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 112162668904506) (lf 1515577) (lf 1515577)) (node (lf 2023635) (lf 15570108464) (lf 2023635) (lf 2023635)) (lf 8389615675)) (node (node (lf 10671579283) (lf 105562780467216) (lf 10671579283) (lf 10671579283)) (node (lf 565315) (lf 950367284521107492) (lf 565315) (lf 565315)) (lf 1843423) (lf 3227925)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10671546511) (lf 864774695634042904) (lf 10671546511) (lf 10671546511)) (node (lf 8412670172895966150788) (lf 14161428530) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 942187)) (node (node (lf 84122371432583) (lf 3424597) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999399) (lf 13690830876) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886871749) (lf 8707908112678497615880) (lf 130305886871749) (lf 130305886871749)) (lf 1049465172316979368)) (node (node (lf 10671497359) (lf 1144021517400522768) (lf 10671497359) (lf 10671497359)) (node (lf 4362477609) (lf 1008898683830009896) (lf 4362477609) (lf 4362477609)) (node (lf 1008921229322191048) (lf 91270471270436) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16443662515)) (node (node (lf 954862087250813074) (lf 14228676692) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 32439015923739) (lf 116562057658446) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368585) (lf 127555697705016) (lf 14564368585) (lf 14564368585)) (lf 17114816759))) (node (node (node (lf 1409359877) (lf 3178801) (lf 1409359877) (lf 1409359877)) (node (lf 123158188507280) (lf 6862999526919656341528) (lf 123158188507280) (lf 123158188507280)) (node (lf 57729796874249) (lf 16376291444) (lf 57729796874249) (lf 57729796874249)) (lf 1597603)) (node (node (lf 7379454313395251101828) (lf 3162467) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160359) (lf 1008922871206674460) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707854107422429315212) (lf 882782497342357516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040943819)) (node (node (lf 44531361882121) (lf 107212987154460) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089973376418857106) (lf 105565196386356) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762089264516544363790356) (lf 8781532974780047196196) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 68727329300533)) (node (node (lf 31337759301653) (lf 954875284275494988) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564735) (lf 7600977402648716738632) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 129755526299716) (lf 1827019) (lf 1827019)) (lf 3195139))) (node (node (node (lf 11074183301) (lf 3211583) (lf 11074183301) (lf 11074183301)) (node (lf 10773348927598900822020) (lf 7379535382582227583000) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128106595131529) (lf 76974940848136) (lf 128106595131529) (lf 128106595131529)) (lf 15906676933)) (node (node (lf 13624500363) (lf 3375481) (lf 13624500363) (lf 13624500363)) (node (lf 11611234443) (lf 105563719991326) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125297806) (lf 8781388847497343172622) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 130307430383788)) (node (node (lf 14026940553) (lf 13087604776) (lf 14026940553) (lf 14026940553)) (node (lf 134702322573477) (lf 7600923348458071916596) (lf 134702322573477) (lf 134702322573477)) (node (lf 974931) (lf 114360618450986) (lf 974931) (lf 974931)) (lf 139654554599654)) (node (node (lf 101715094446217) (lf 6862900443329807499280) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325151) (lf 14161133582) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 9003074071839315427408) (lf 6241820701) (lf 6241820701)) (lf 3244301))) (node (node (node (lf 13356032135) (lf 3457353) (lf 13356032135) (lf 13356032135)) (node (lf 1324114368224616482) (lf 927828389891653660) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 15772262603) (lf 6789149491433807593480) (lf 15772262603) (lf 15772262603)) (lf 16040911015)) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819194023) (lf 810740300225347624) (lf 12819194023) (lf 12819194023)) (node (lf 53331750395921) (lf 9002776801278559600660) (lf 53331750395921) (lf 53331750395921)) (lf 7449976881)) (node (node (lf 29139004497941) (lf 107214464319540) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639465) (lf 12483264570) (lf 3825639465) (lf 3825639465)) (node (lf 2023623) (lf 936856480001851440) (lf 2023623) (lf 2023623)) (lf 17114816699)) (node (node (lf 12550627467) (lf 116557896908816) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 1062965521542905892) (lf 1663171) (lf 1663171)) (lf 1843297) (lf 3424537)))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 1335429) (lf 1335429)) (node (lf 12953313433) (lf 6641539518842936737816) (lf 12953313433) (lf 12953313433)) (node (lf 5302181895) (lf 950363987328352312) (lf 5302181895) (lf 5302181895)) (lf 1990885)) (node (node (lf 110511187370119) (lf 3359063) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727649128485) (lf 1015836) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306155323589) (lf 6124958620587021942796) (lf 130306155323589) (lf 130306155323589)) (lf 7449976939)) (node (node (lf 10671480967) (lf 810731499300347928) (lf 10671480967) (lf 10671480967)) (node (lf 1466419) (lf 12483657786) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 11006246948) (lf 1728595) (lf 1728595)) (lf 9224480056519836713138)) (node (node (lf 1677910035) (lf 1015875) (lf 1677910035) (lf 1677910035)) (node (lf 11585104749883086422042) (lf 139652204838996) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564270233) (lf 8560226100085774745656) (lf 14564270233) (lf 14564270233)) (lf 17114783935))) (node (node (node (lf 2483134469) (lf 3195187) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 7822230218754297856024) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877768) (lf 1071972722542493758) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7047258149)) (node (node (lf 1006739467) (lf 3309923) (lf 1006739467) (lf 1006739467)) (node (lf 128104447385737) (lf 92369580261406) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028331806735) (lf 101164465455116) (lf 61028331806735) (lf 61028331806735)) (lf 9224444023324234301610)) (node (node (lf 10035389090457605750796) (lf 1597468) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64325255864371) (lf 116560312827956) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206597) (lf 828753594659766310) (lf 134705007206597) (lf 134705007206597)) (lf 134706416615636)) (node (node (lf 10330573011789929414664) (lf 116561319788628) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216705567) (lf 950349690455752712) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056403) (lf 130855843250256) (lf 2056403) (lf 2056403)) (lf 3285391))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 99517145063557) (lf 7600923333064909127704) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107668906121) (lf 639585917098639368) (lf 128107668906121) (lf 128107668906121)) (lf 15369543845)) (node (node (lf 15944059559941) (lf 3473785) (lf 15944059559941) (lf 15944059559941)) (node (lf 12550758539) (lf 116558836432926) (lf 12550758539) (lf 12550758539)) (node (lf 44535523156041) (lf 101164599672846) (lf 44535523156041) (lf 44535523156041)) (lf 8523735119)) (node (node (lf 82814444134824463330082835) (lf 1409059) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702591025301) (lf 9371846808334429126708) (lf 134702591025301) (lf 134702591025301)) (node (lf 974871) (lf 12348489776) (lf 974871) (lf 974871)) (lf 1693418338862825560)) (node (node (lf 119309428007049) (lf 7084306408210998558736) (lf 119309428007049) (lf 119309428007049)) (node (lf 175926223028280) (lf 14161182740) (lf 175926223028280) (lf 175926223028280)) (lf 15101305045) (lf 3293455))) (node (node (node (lf 22541666164743) (lf 3375437) (lf 22541666164743) (lf 22541666164743)) (node (lf 15503532199) (lf 11274616860) (lf 15503532199) (lf 15503532199)) (node (lf 1679437) (lf 9127198728) (lf 1679437) (lf 1679437)) (lf 1908841)) (node (node (lf 918828891648401546) (lf 3506559) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040583339) (lf 112161460944936) (lf 16040583339) (lf 16040583339)) (node (lf 5436416017) (lf 101165002326036) (lf 5436416017) (lf 5436416017)) (lf 7315726417)) (node (node (lf 46732801187861) (lf 13087752250) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543129) (lf 113262583201856) (lf 4362543129) (lf 4362543129)) (node (lf 1777753) (lf 1071971067906097200) (lf 1777753) (lf 1777753)) (lf 14020088513050675347548)) (node (node (lf 10478164980977407000588) (lf 7084387473004291375120) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115941660810297348) (lf 950360687585460262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1585320401457348688) (lf 3375389)))) (node (node (node (node (lf 1597575) (lf 3260711) (lf 1597575) (lf 1597575)) (node (lf 15101075615) (lf 7600770210677578252312) (lf 15101075615) (lf 15101075615)) (node (lf 13490512007) (lf 14161576004) (lf 13490512007) (lf 13490512007)) (lf 1990887)) (node (node (lf 92919001325701) (lf 3318163) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339370061833) (lf 918839882200645660) (lf 31339370061833) (lf 31339370061833)) (node (lf 130306960629957) (lf 8781289767206029213708) (lf 130306960629957) (lf 130306960629957)) (lf 7449960491)) (node (node (lf 1187857) (lf 10201096216) (lf 1187857) (lf 1187857)) (node (lf 102816485367955) (lf 13825835086) (lf 102816485367955) (lf 102816485367955)) (node (lf 679955) (lf 101166076067876) (lf 679955) (lf 679955)) (lf 68727329415253)) (node (node (lf 2080563207) (lf 17047249022) (lf 2080563207) (lf 2080563207)) (node (lf 102816351084699) (lf 7600923351756606799930) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007691) (lf 9003056044246666379320) (lf 1007691) (lf 1007691)) (lf 9408965512754617893054))) (node (node (node (lf 4630814725) (lf 3326259) (lf 4630814725) (lf 4630814725)) (node (lf 1368227) (lf 105563317338136) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 1071972723750453328) (lf 110514274869385) (lf 110514274869385)) (lf 7852564549)) (node (node (lf 5033287691) (lf 3375473) (lf 5033287691) (lf 5033287691)) (node (lf 1044928033423917192) (lf 6862999530218191224862) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465358) (lf 129751768203276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389501005)) (node (node (lf 9731956877) (lf 13087244316) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 7084387492795500675124) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 101166210285606) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1103514964915290292)) (node (node (lf 10268893333) (lf 83572547584016) (lf 10268893333) (lf 10268893333)) (node (lf 106115691405471) (lf 14161084424) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056347) (lf 134155988795496) (lf 2056347) (lf 2056347)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 125905692565637) (lf 8265042148516679974936) (lf 125905692565637) (lf 125905692565637)) (node (lf 8560262138234951729288) (lf 6125057697579801018376) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7047274535)) (node (node (lf 9887797105876965343236) (lf 3375485) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130303739125901) (lf 7084387480700872769566) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412361) (lf 134149948997646) (lf 53331750412361) (lf 53331750412361)) (lf 16040943823)) (node (node (lf 10403111059) (lf 116561320181844) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319124) (lf 9371900851529957670964) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777863) (lf 1098979471933243440) (lf 1777863) (lf 1777863)) (lf 1693417238545760312)) (node (node (lf 1946378259) (lf 7379508356586416799760) (lf 1946378259) (lf 1946378259)) (node (lf 12953575609) (lf 122606552743972) (lf 12953575609) (lf 12953575609)) (lf 794719) (lf 3522833))) (node (node (node (lf 22541666230281) (lf 3490125) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786663461) (lf 1409052) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551661581) (lf 101164197019656) (lf 59928551661581) (lf 59928551661581)) (lf 860201)) (node (node (lf 43432789811215) (lf 9663963152) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040386703) (lf 11275305000) (lf 16040386703) (lf 16040386703)) (node (lf 114912858316945) (lf 129752305074196) (lf 114912858316945) (lf 114912858316945)) (lf 1657385143260479568)) (node (node (lf 117108257235091) (lf 13087801408) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288703129) (lf 139650862661696) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973385241) (lf 101167015591986) (lf 5973385241) (lf 5973385241)) (lf 14020088513050675347548)) (node (node (lf 1302559) (lf 9371810759746200797200) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 1044957720237375526) (lf 125908377215173) (lf 125908377215173)) (lf 1843409) (lf 3490077))))) (node (node (node (node (node (lf 90117) (lf 3473695) (lf 90117) (lf 90117)) (node (lf 10671579287) (lf 918813497142902800) (lf 10671579287) (lf 10671579287)) (node (lf 7822338331541218279556) (lf 116012436029488) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 876647)) (node (node (lf 79791760605864921497911300) (lf 3490127) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 12482723868) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114897932) (lf 129751499767816) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 128108541542600)) (node (node (lf 9731956875) (lf 900827137522073616) (lf 9731956875) (lf 9731956875)) (node (lf 130854635782286) (lf 864783495753891880) (lf 130854635782286) (lf 130854635782286)) (node (lf 114912724066449) (lf 8781587009179482718228) (lf 114912724066449) (lf 114912724066449)) (lf 111830139851395719213236274)) (node (node (lf 117110136283269) (lf 14227767331) (lf 117110136283269) (lf 117110136283269)) (node (lf 864792845361676440) (lf 116561923440716) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 5973286937) (lf 104465953177656) (lf 5973286937) (lf 5973286937)) (lf 14093884496544365527102))) (node (node (node (lf 1597587) (lf 3260715) (lf 1597587) (lf 1597587)) (node (lf 105563720712336) (lf 918828892184739864) (lf 105563720712336) (lf 105563720712336)) (node (lf 57729796874309) (lf 15839420524) (lf 57729796874309) (lf 57729796874309)) (lf 1925283)) (node (node (lf 110512261243017) (lf 3490145) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 954876376337989660) (lf 92919941079177) (lf 92919941079177)) (node (lf 8117504253868195217548) (lf 8781388846397831544844) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15906726091)) (node (node (lf 44531361898505) (lf 1008913529116033048) (lf 44531361898505) (lf 44531361898505)) (node (lf 1089973376486105250) (lf 918844286689706056) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1744981) (lf 129753378816036) (lf 1744981) (lf 1744981)) (lf 7852564565)) (node (node (lf 10671546503) (lf 1008916280780783688) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372998013082) (lf 927847084676726848) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810635) (lf 134153170223166) (lf 1810635) (lf 1810635)) (lf 17047486656))) (node (node (node (lf 10000375941) (lf 3506491) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927599102173218) (lf 123155503644696) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 114912455598217) (lf 5239505895649074839560) (lf 114912455598217) (lf 114912455598217)) (lf 15638241477)) (node (node (lf 10403045515) (lf 3506545) (lf 10403045515) (lf 10403045515)) (node (lf 1342130966965346338) (lf 810734802667208734) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 131405532684431) (lf 6125057700878335901710) (lf 131405532684431) (lf 131405532684431)) (lf 130307833233580)) (node (node (lf 9731940489) (lf 954870333990141982) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740197) (lf 8264979113515059462196) (lf 101716973740197) (lf 101716973740197)) (node (lf 974937) (lf 8560226090190170095654) (lf 974937) (lf 974937)) (lf 974951)) (node (node (lf 10268876937) (lf 1008885487810871312) (lf 10268876937) (lf 10268876937)) (node (lf 12819325087) (lf 950349690858405902) (lf 12819325087) (lf 12819325087)) (node (lf 6510321693) (lf 9002947964452679057476) (lf 6510321693) (lf 6510321693)) (lf 3293449))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 1008889887736987672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302214667) (lf 8560027915313891016712) (lf 5302214667) (lf 5302214667)) (lf 15638257831)) (node (node (lf 112711552835723) (lf 3506557) (lf 112711552835723) (lf 112711552835723)) (node (lf 129753983303820) (lf 954849990743326750) (lf 129753983303820) (lf 129753983303820)) (node (lf 5436465169) (lf 9002947934765865107470) (lf 5436465169) (lf 5436465169)) (lf 1144045712696983758)) (node (node (lf 15944596496403) (lf 837768497676632116) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953542185) (lf 113262180548666) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728663) (lf 15838576688) (lf 1728663) (lf 1728663)) (lf 8523833403)) (node (node (lf 10671579275) (lf 109960827043856) (lf 10671579275) (lf 10671579275)) (node (lf 614467) (lf 950373881590972452) (lf 614467) (lf 614467)) (lf 1827023) (lf 3277077)))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1106053) (lf 1106053)) (node (lf 12819095695) (lf 927825091356753944) (lf 12819095695) (lf 12819095695)) (node (lf 1630279) (lf 1062965522482430002) (lf 1630279) (lf 1630279)) (lf 106994141370981130044981282)) (node (node (lf 92918464454791) (lf 3473749) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112241161) (lf 13825064988) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 8781695088973470040072) (lf 112713566560397) (lf 112713566560397)) (lf 128108541313192)) (node (node (lf 13892722831) (lf 107212584484888) (lf 13892722831) (lf 13892722831)) (node (lf 3288670225) (lf 12081004596) (lf 3288670225) (lf 3288670225)) (node (lf 1008921229322190992) (lf 7674593222366639472676) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16846348531)) (node (node (lf 954862087049461892) (lf 15033983072) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 67623924949035) (lf 13825441870) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564368537) (lf 129754720993336) (lf 14564368537) (lf 14564368537)) (lf 17114816751))) (node (node (node (lf 2483101701) (lf 3244337) (lf 2483101701) (lf 2483101701)) (node (lf 1008911880251703440) (lf 7379508360984463310872) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 99135754527527676485877828) (lf 16375513183) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8929278100447367282850)) (node (node (lf 7379454317793297612932) (lf 3195235) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447402121) (lf 1144030862041055260) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898083468) (lf 936825693676109836) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040943787)) (node (node (lf 44533509398541) (lf 286748) (lf 44533509398541) (lf 44533509398541)) (node (lf 1482805) (lf 109963242962996) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 8560226089090658467876) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727329169461)) (node (node (lf 31337759301641) (lf 112163273277516) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738356244511) (lf 1008922873085821012) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056415) (lf 134153572876356) (lf 2056415) (lf 2056415)) (lf 3227907))) (node (node (node (lf 13221666949) (lf 3244351) (lf 13221666949) (lf 13221666949)) (node (lf 99517413531813) (lf 7527109335172172431384) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668971721) (lf 7231754255613330292744) (lf 128107668971721) (lf 128107668971721)) (lf 15906676901)) (node (node (lf 7453250302387237781643) (lf 3408249) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 109961766567966) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092566125265038) (lf 7231871352502177021966) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1957999)) (node (node (lf 936828446616682632) (lf 918841537642201128) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702322573461) (lf 7822284277342989189172) (lf 134702322573461) (lf 134702322573461)) (node (lf 679959) (lf 129753781469226) (lf 679959) (lf 679959)) (lf 7986913337)) (node (node (lf 12416393353) (lf 7084261372214724771856) (lf 12416393353) (lf 12416393353)) (node (lf 1144019871287689374) (lf 950349691261059092) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 8389369933) (lf 3293453))) (node (node (node (lf 7305658333200028598407) (lf 3490121) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10847144904496058220550) (lf 954849988058529820) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980235) (lf 91268592222216) (lf 13758980235) (lf 13758980235)) (lf 16577781927)) (node (node (lf 112711552835717) (lf 3408255) (lf 112711552835717) (lf 112711552835717)) (node (lf 11476983951) (lf 102265856147496) (lf 11476983951) (lf 11476983951)) (node (lf 5436448785) (lf 9932505108) (lf 5436448785) (lf 5436448785)) (lf 7449944145)) (node (node (lf 46731190542357) (lf 12482723875) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639449) (lf 139650460008506) (lf 3825639449) (lf 3825639449)) (node (lf 1630359) (lf 1044942872669356080) (lf 1630359) (lf 1630359)) (lf 16846315707)) (node (node (lf 837756402512576650) (lf 123154966773776) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1613893) (lf 1071972720797663268) (lf 1613893) (lf 1613893)) (lf 12986944728738600517712) (lf 3473689)))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1597573) (lf 1597573)) (node (lf 15100797081) (lf 86871619387416) (lf 15100797081) (lf 15100797081)) (node (lf 6912794631) (lf 1062965522885083192) (lf 6912794631) (lf 6912794631)) (lf 1876163)) (node (node (lf 110512261111943) (lf 3359067) (lf 110512261111943) (lf 110512261111943)) (node (lf 31338833158153) (lf 17046683676) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724033677) (lf 639588116121894924) (lf 114912724033677) (lf 114912724033677)) (lf 7315742795)) (node (node (lf 13892706439) (lf 810731500307120152) (lf 13892706439) (lf 13892706439)) (node (lf 11289668610479358230546) (lf 12886310976) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 696403) (lf 1044925280483147812) (lf 696403) (lf 696403)) (lf 2007157)) (node (node (lf 2080579607) (lf 1597564) (lf 2080579607) (lf 2080579607)) (node (lf 105015911276715) (lf 15033401440) (lf 105015911276715) (lf 105015911276715)) (node (lf 761931) (lf 8707800052675719594040) (lf 761931) (lf 761931)) (lf 17114718399))) (node (node (node (lf 4630618117) (lf 3227955) (lf 4630618117) (lf 4630618117)) (node (lf 352291) (lf 8264952076524132401176) (lf 352291) (lf 352291)) (node (lf 99135754527527676485861384) (lf 1062965523690389572) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7852630117)) (node (node (lf 2885787659) (lf 3342691) (lf 2885787659) (lf 2885787659)) (node (lf 128105521160329) (lf 7084306415907579953182) (lf 128105521160329) (lf 128105521160329)) (node (lf 61028197556239) (lf 7674674273965792755724) (lf 61028197556239) (lf 61028197556239)) (lf 1941613)) (node (node (lf 10035389090457605750792) (lf 109964249595932) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 29140480991253) (lf 123157382692916) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330671253) (lf 11140464678) (lf 121510330671253) (lf 121510330671253)) (lf 134706416615604)) (node (node (lf 10330573028832560988180) (lf 123158389555296) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1432179870104240158) (lf 950350789967396872) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1728667) (lf 134154378182736) (lf 1728667) (lf 1728667)) (lf 3293443))) (node (node (node (lf 1006706695) (lf 3440961) (lf 1006706695) (lf 1006706695)) (node (lf 125906229469349) (lf 7822284261949826400280) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560262142083443769540) (lf 78074452492296) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9003074085041038983332)) (node (node (lf 42333143965709) (lf 3506553) (lf 42333143965709) (lf 42333143965709)) (node (lf 15772115115) (lf 123155906297886) (lf 15772115115) (lf 15772115115)) (node (lf 53331750412365) (lf 7674674275065304383502) (lf 53331750412365) (lf 53331750412365)) (lf 69826438324303)) (node (node (lf 10134659219) (lf 1409187) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 9371864822732938641460) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038938879508502) (lf 936849882931986480) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1693418338862825528)) (node (node (lf 7969822186296669536392) (lf 11543904272) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 175926223028272) (lf 1062965520469164052) (lf 175926223028272) (lf 175926223028272)) (lf 15101305037) (lf 3375377))) (node (node (node (lf 40133852209159) (lf 3391821) (lf 40133852209159) (lf 40133852209159)) (node (lf 15503515783) (lf 864783491727163420) (lf 15503515783) (lf 15503515783)) (node (lf 42336231399437) (lf 882780298319101960) (lf 42336231399437) (lf 42336231399437)) (lf 860263)) (node (node (lf 918828891447050372) (lf 3539327) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040419471) (lf 113260972589096) (lf 16040419471) (lf 16040419471)) (node (lf 6510223377) (lf 9002839851673342902292) (lf 6510223377) (lf 6510223377)) (lf 7315726385)) (node (node (lf 83417800140907063963435012) (lf 12885426211) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825541145) (lf 116561118134336) (lf 3825541145) (lf 3825541145)) (node (lf 6510288981) (lf 1098992666072973360) (lf 6510288981) (lf 6510288981)) (lf 1711436586065756268)) (node (node (lf 1279072873654468628) (lf 9371783738148436525072) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 97926681115943859833552900) (lf 14161330214) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1585320401457315920) (lf 3391773)))) (node (node (node (node (lf 1204363) (lf 3309863) (lf 1204363) (lf 1204363)) (node (lf 12953264273) (lf 92369177608216) (lf 12953264273) (lf 12953264273)) (node (lf 13893165191) (lf 13959323728) (lf 13893165191) (lf 13893165191)) (lf 1892547)) (node (node (lf 110511187370117) (lf 3375457) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728186064937) (lf 927847081589604380) (lf 57728186064937) (lf 57728186064937)) (node (lf 121509793800333) (lf 6125057699778824273932) (lf 121509793800333) (lf 121509793800333)) (lf 8255266859)) (node (node (lf 9346855575561) (lf 13087473688) (lf 9346855575561) (lf 9346855575561)) (node (lf 133603213615283) (lf 14228488276) (lf 133603213615283) (lf 133603213615283)) (node (lf 1745107) (lf 8560118002699601379364) (lf 1745107) (lf 1745107)) (lf 68727329415221)) (node (node (lf 10268893331) (lf 954870336271843392) (lf 10268893331) (lf 10268893331)) (node (lf 138001260109995) (lf 8265096210403906191418) (lf 138001260109995) (lf 138001260109995)) (node (lf 614427) (lf 114361960628286) (lf 614427) (lf 614427)) (lf 17114603713))) (node (node (node (lf 9463472261) (lf 3391797) (lf 9463472261) (lf 9463472261)) (node (lf 1400995) (lf 109961363914776) (lf 1400995) (lf 1400995)) (node (lf 128107132035271) (lf 1098994321514725456) (lf 128107132035271) (lf 128107132035271)) (lf 7852564517)) (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 1044936279962468488) (lf 7084360459103108497438) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929432590) (lf 130851279847436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13429788191944845590604)) (node (node (lf 114908697059469) (lf 139651063988252) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864357) (lf 7379535397975390371892) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 8560118003799113007142) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 134705476960436)) (node (node (lf 84122774184073) (lf 684626316519211024) (lf 84122774184073) (lf 84122774184073)) (node (lf 140200686117051) (lf 1062965519663857672) (lf 140200686117051) (lf 140200686117051)) (node (lf 9224371956932425629850) (lf 130857722298476) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3178821) (lf 10134560903) (lf 10134560903)) (node (lf 125906229436549) (lf 8265060162915189489688) (lf 125906229436549) (lf 125906229436549)) (node (lf 8560262142083443769480) (lf 738665108900970504) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449927719)) (node (node (lf 9887797112474236461066) (lf 3391869) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 130303739076749) (lf 8264979101420431556638) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465225) (lf 7674728318260832927758) (lf 5436465225) (lf 5436465225)) (lf 140203773452495)) (node (node (lf 12013723795) (lf 13087637628) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 1008905280899776564) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2023641) (lf 12751192112) (lf 2023641) (lf 2023641)) (lf 2056315)) (node (node (lf 1946378251) (lf 7527082309176361648144) (lf 1946378251) (lf 1946378251)) (node (lf 1581247) (lf 950357388916310052) (lf 1581247) (lf 1581247)) (lf 778319) (lf 3391763))) (node (node (node (lf 40133852274697) (lf 3359055) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833174565) (lf 116559775957020) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114947140) (lf 8560117987306438590472) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7047028777)) (node (node (lf 43432789794827) (lf 10939924496) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040583311) (lf 139649252048936) (lf 16040583311) (lf 16040583311)) (node (lf 123709085573321) (lf 134150351650836) (lf 123709085573321) (lf 123709085573321)) (lf 1657385143260282928)) (node (node (lf 117110136283283) (lf 13423370312) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973658265) (lf 116561655005256) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510288969) (lf 104465550524466) (lf 6510288969) (lf 6510288969)) (lf 1711436585663037532)) (node (node (lf 10551960965571011592206) (lf 7527172381168909221904) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111478853765) (lf 1062965521677123622) (lf 117111478853765) (lf 117111478853765)) (lf 843877) (lf 3522845))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 90119) (lf 90119)) (node (lf 10671579279) (lf 954842294161932304) (lf 10671579279) (lf 10671579279)) (node (lf 8412634141899923931268) (lf 127558314950704) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 942183)) (node (node (lf 79791760605869320014209030) (lf 3375445) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128487) (lf 12885426204) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082885) (lf 134149546344456) (lf 114912724082885) (lf 114912724082885)) (lf 128108541542568)) (node (node (lf 9731956871) (lf 918841536031588368) (lf 9731956871) (lf 9731956871)) (node (lf 130854635749518) (lf 9371810772940340330536) (lf 130854635749518) (lf 130854635749518)) (node (lf 123709085556881) (lf 747687701318516772) (lf 123709085556881) (lf 123709085556881)) (lf 16577896691)) (node (node (lf 810731505810817156) (lf 14228414548) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1531963) (lf 123158993305676) (lf 1531963) (lf 1531963)) (node (lf 729113) (lf 107764488110136) (lf 729113) (lf 729113)) (lf 14093884494345342271550))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123155906756752) (lf 954857689203769368) (lf 123155906756752) (lf 123155906756752)) (node (lf 44535120437257) (lf 15839518828) (lf 44535120437257) (lf 44535120437257)) (lf 1990851)) (node (node (lf 6198790635083801870468) (lf 3514795) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 1008919572671741980) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707800064226900869260) (lf 91268860657676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906726059)) (node (node (lf 44533509398543) (lf 107212585271320) (lf 44533509398543) (lf 44533509398543)) (node (lf 1089970077883973778) (lf 954875282731991116) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 64327135043605) (lf 134151425392676) (lf 64327135043605) (lf 64327135043605)) (lf 7852433461)) (node (node (lf 711652314142883974) (lf 109964250021960) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1126002723126591642) (lf 8265096213702441074752) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056413) (lf 114362363281476) (lf 2056413) (lf 2056413)) (lf 1835200))) (node (node (node (lf 11074117765) (lf 3522875) (lf 11074117765) (lf 11074117765)) (node (lf 10773348921001831055364) (lf 10201563160) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107668906181) (lf 6051162634893771505672) (lf 128107668906181) (lf 128107668906181)) (lf 15638241445)) (node (node (lf 11476787339) (lf 3359091) (lf 11476787339) (lf 11476787339)) (node (lf 1342130965958639626) (lf 9371756724247253647390) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8781650092566125297862) (lf 7231862345302922264590) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1067481769849749676)) (node (node (lf 114908697043081) (lf 11274616867) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702591025331) (lf 837768495059386420) (lf 134702591025331) (lf 134702591025331)) (node (lf 729111) (lf 9002947947960004640806) (lf 729111) (lf 729111)) (lf 17114783987)) (node (node (lf 12416393365) (lf 6641539514444890226704) (lf 12416393365) (lf 12416393365)) (node (lf 17114325179) (lf 950350790370050062) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 8707908152260916215888) (lf 6241820749) (lf 6241820749)) (lf 3178765))) (node (node (node (lf 13355835527) (lf 3408201) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 10603446300) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 8781388844198808289288) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577847527)) (node (node (lf 95117487743109) (lf 3539325) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062944631225090188) (lf 11544100904) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436448841) (lf 8781695092272004923406) (lf 5436448841) (lf 5436448841)) (lf 7449976937)) (node (node (lf 46731190509587) (lf 918841538447507508) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953542169) (lf 116560715481146) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827015) (lf 15972810800) (lf 1827015) (lf 1827015)) (lf 17114816755)) (node (node (lf 12550660251) (lf 112159850332176) (lf 12550660251) (lf 12550660251)) (node (lf 1614019) (lf 1004417077119418404) (lf 1614019) (lf 1614019)) (lf 2089183) (lf 3375385)))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 1138821) (lf 1138821)) (node (lf 8191210140077751713934) (lf 954846689523630104) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5302198343) (lf 1071972721737187378) (lf 5302198343) (lf 5302198343)) (lf 1892581)) (node (node (lf 110510650499207) (lf 3490133) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339370061861) (lf 14227767324) (lf 31339370061861) (lf 31339370061861)) (node (lf 130305886871693) (lf 9003056017858387312648) (lf 130305886871693) (lf 130305886871693)) (lf 128108407095464)) (node (node (lf 10671480971) (lf 94568200822808) (lf 10671480971) (lf 10671480971)) (node (lf 4362477585) (lf 900818893063913524) (lf 4362477585) (lf 4362477585)) (node (lf 1008921229322158224) (lf 8560036937906308562980) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16577880243)) (node (node (lf 954862087250813060) (lf 1015843) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11585104751532957909018) (lf 123159530176596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272265) (lf 130854232637496) (lf 15101272265) (lf 15101272265)) (lf 17114816703))) (node (node (node (lf 4630585349) (lf 3309873) (lf 4630585349) (lf 4630585349)) (node (lf 123158188458128) (lf 7527082313574408159256) (lf 123158188458128) (lf 123158188458128)) (node (lf 99135164195684672269221896) (lf 950373883335802942) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1876069)) (node (node (lf 7379454317793767399558) (lf 3228003) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716168319113) (lf 1144037459110920220) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 1044912086343614476) (lf 1695823) (lf 1695823)) (lf 16846250155)) (node (node (lf 44533509398537) (lf 1335324) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638579237) (lf 112162266251316) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771141) (lf 8781587017975575740452) (lf 134704738771141) (lf 134704738771141)) (lf 134706483601589)) (node (node (lf 31337759285257) (lf 1144026468625399884) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823350956091) (lf 116009483362340) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826971) (lf 127557308317776) (lf 1826971) (lf 1826971)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (node (lf 95119098552453) (lf 7600896311467144855576) (lf 95119098552453) (lf 95119098552453)) (node (lf 119311039013001) (lf 6051171642093026263048) (lf 119311039013001) (lf 119311039013001)) (lf 16443547845)) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 102815948431499) (lf 112160789856286) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 9529851918) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7449960527)) (node (node (lf 1204243) (lf 954870334661230632) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 864790092823658548) (lf 101716973625493) (lf 101716973625493)) (node (lf 974919) (lf 9002947950159027896362) (lf 974919) (lf 974919)) (lf 7986815033)) (node (node (lf 14563877001) (lf 9371657637358869921808) (lf 14563877001) (lf 14563877001)) (node (lf 1581121) (lf 950350790772703252) (lf 1581121) (lf 1581121)) (lf 6241755165) (lf 3211535))) (node (node (node (lf 1122313) (lf 3244363) (lf 1122313) (lf 1122313)) (node (lf 10847144904496058220550) (lf 1008893184392282140) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893197963) (lf 8560036922513145774088) (lf 13893197963) (lf 13893197963)) (lf 15503777959)) (node (node (lf 774698310208405636) (lf 3441023) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040419495) (lf 105564391079976) (lf 16040419495) (lf 16040419495)) (node (lf 6510223433) (lf 97866467393556) (lf 6510223433) (lf 6510223433)) (lf 7449944113)) (node (node (lf 46732801155093) (lf 12483584058) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953443865) (lf 109964048269376) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023575) (lf 1044949469739221040) (lf 2023575) (lf 2023575)) (lf 16846250171)) (node (node (lf 51129237020685) (lf 9664692240) (lf 51129237020685) (lf 51129237020685)) (node (lf 46734412161093) (lf 122606686961702) (lf 46734412161093) (lf 46734412161093)) (lf 12986944728738600517712) (lf 3490073)))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 1138823) (lf 1138823)) (node (lf 12953313425) (lf 6862900447727854010392) (lf 12953313425) (lf 12953313425)) (node (lf 13893181639) (lf 1071972722139840568) (lf 13893181639) (lf 13893181639)) (lf 1876131)) (node (node (lf 92918464454789) (lf 3391835) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728185999397) (lf 864793387331960860) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510062301325) (lf 78074720927756) (lf 121510062301325) (lf 121510062301325)) (lf 7315742763)) (node (node (lf 13892837519) (lf 10200834072) (lf 13892837519) (lf 13892837519)) (node (lf 11289920815357093109794) (lf 13423181896) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 680003) (lf 1062939679261065252) (lf 680003) (lf 680003)) (lf 8389566579)) (node (node (lf 1677910023) (lf 17046683683) (lf 1677910023) (lf 1677910023)) (node (lf 105015911211163) (lf 139653010145376) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007709) (lf 9002947957855609290808) (lf 1007709) (lf 1007709)) (lf 140204578889919))) (node (node (node (lf 2483200005) (lf 3277107) (lf 2483200005) (lf 2483200005)) (node (lf 417827) (lf 810731504132325400) (lf 417827) (lf 417827)) (node (lf 114912455614661) (lf 1044951125986181200) (lf 114912455614661) (lf 114912455614661)) (lf 7315693637)) (node (node (lf 5033271307) (lf 3244397) (lf 5033271307) (lf 5033271307)) (node (lf 828755251310133384) (lf 11544018974) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644900102929465414) (lf 107761535320076) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8389501035)) (node (node (lf 10035389090457605734408) (lf 116559171977244) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64324987412517) (lf 12080611380) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 1044926379994775590) (lf 134704470204565) (lf 134704470204565)) (lf 134706416484532)) (node (node (lf 10330573028832560988168) (lf 139651063988348) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1432213955031851066) (lf 950357387037261832) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 2056395) (lf 129757942218856) (lf 2056395) (lf 2056395)) (lf 3326211))) (node (node (node (lf 2617319431) (lf 3506497) (lf 2617319431) (lf 2617319431)) (node (lf 99517413499013) (lf 8265006119719660945432) (lf 99517413499013) (lf 99517413499013)) (node (lf 7969930299079227113608) (lf 7674485120582419595272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1892455)) (node (node (lf 42333143932933) (lf 3187075) (lf 42333143932933) (lf 42333143932933)) (node (lf 95119232770189) (lf 10604216350) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465229) (lf 114358739402766) (lf 5436465229) (lf 5436465229)) (lf 140203773485263)) (node (node (lf 10403094675) (lf 1597612) (lf 10403094675) (lf 10403094675)) (node (lf 828761849185206420) (lf 927840487606960180) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777875) (lf 1044936275599491120) (lf 1777875) (lf 1777875)) (lf 1693418338862694456)) (node (node (lf 1269787) (lf 98965710602256) (lf 1269787) (lf 1269787)) (node (lf 1441187619047669808) (lf 950350791846445092) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 14832804045) (lf 3440913))) (node (node (node (lf 13745036271621) (lf 3440973) (lf 13745036271621) (lf 13745036271621)) (node (lf 1035920284480454790) (lf 918826688060915740) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928820162629) (lf 936823494652854280) (lf 59928820162629) (lf 59928820162629)) (lf 860261)) (node (node (lf 918828891648401540) (lf 1597475) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819161231) (lf 116559507521576) (lf 12819161231) (lf 12819161231)) (node (lf 114912858317001) (lf 104463537258516) (lf 114912858317001) (lf 114912858317001)) (lf 7315529777)) (node (node (lf 83418980840614172431630340) (lf 12886237248) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511056563710483300376) (lf 123158187999296) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 5973385289) (lf 1099005860212703280) (lf 5973385289) (lf 5973385289)) (lf 1711436586065756252)) (node (node (lf 1279072873654468620) (lf 7600923328666862616592) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 117111747322053) (lf 950363986120392742) (lf 117111747322053) (lf 117111747322053)) (lf 1843421) (lf 3440925)))) (node (node (node (node (lf 1335435) (lf 3162411) (lf 1335435) (lf 1335435)) (node (lf 15100747921) (lf 8264898033328603856920) (lf 15100747921) (lf 15100747921)) (node (lf 8486430125394151096454) (lf 14161674320) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1892515)) (node (node (lf 110512261111941) (lf 3408225) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727649128457) (lf 954868679756480540) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886822541) (lf 7231862344203410636812) (lf 130305886822541) (lf 130305886822541)) (lf 7181262891)) (node (node (lf 26939175854093) (lf 900827138058944536) (lf 26939175854093) (lf 26939175854093)) (node (lf 133602810945683) (lf 15033794656) (lf 133602810945683) (lf 133602810945683)) (node (lf 1728707) (lf 104464611000356) (lf 1728707) (lf 1728707)) (lf 8389566565)) (node (node (lf 10671562903) (lf 107215269625920) (lf 10671562903) (lf 10671562903)) (node (lf 855786745484361882) (lf 8265060184905422045248) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007643) (lf 127556100358206) (lf 1007643) (lf 1007643)) (lf 2080992))) (node (node (node (lf 10000343173) (lf 3522869) (lf 10000343173) (lf 10000343173)) (node (lf 1466531) (lf 112160387203096) (lf 1466531) (lf 1466531)) (node (lf 128106595147913) (lf 1099005866588143720) (lf 128106595147913) (lf 128106595147913)) (lf 6778560549)) (node (node (lf 10403029131) (lf 3441009) (lf 10403029131) (lf 10403029131)) (node (lf 1044936279962452104) (lf 7379508364282998194206) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100949364644899552838074382) (lf 134149814779916) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 130307900154029)) (node (node (lf 9731956873) (lf 10940039198) (lf 9731956873) (lf 9731956873)) (node (lf 64325255864341) (lf 7527109350565335220276) (lf 64325255864341) (lf 64325255864341)) (node (lf 9002984002601856041108) (lf 114360350015526) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023543)) (node (node (lf 10268893321) (lf 756683904920027152) (lf 10268893321) (lf 10268893321)) (node (lf 12953575583) (lf 1071972718918615048) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 134156257230956) (lf 6510321749) (lf 6510321749)) (lf 3178761))) (node (node (node (lf 11208302727) (lf 3195205) (lf 11208302727) (lf 11208302727)) (node (lf 6641602578041397330052) (lf 918817895189413912) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8560262142083443753096) (lf 6789140484234552836104) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040927463)) (node (node (lf 9887797112474236461060) (lf 3416479) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 95119165653132) (lf 9371783745845017919518) (lf 95119165653132) (lf 95119165653132)) (node (lf 44535523123217) (lf 8781532962685419290638) (lf 44535523123217) (lf 44535523123217)) (lf 17114718439)) (node (node (lf 12013756563) (lf 139649520484419) (lf 12013756563) (lf 12013756563)) (node (lf 1098977826827436180) (lf 105565599039546) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777815) (lf 13153894448) (lf 1777815) (lf 1777815)) (lf 8523849851)) (node (node (lf 3959660571) (lf 810727106085814288) (lf 3959660571) (lf 3959660571)) (node (lf 1581241) (lf 14161313828) (lf 1581241) (lf 1581241)) (lf 1040479) (lf 3424531))) (node (node (node (lf 40134926016521) (lf 3408207) (lf 40134926016521) (lf 40134926016521)) (node (lf 22542605918217) (lf 12080021532) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344237589254090412032012) (lf 107761266884616) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7047028777)) (node (node (lf 43432789794823) (lf 9664225296) (lf 43432789794823) (lf 43432789794823)) (node (lf 104465014505614) (lf 7084387486198430908456) (lf 104465014505614) (lf 104465014505614)) (node (lf 114912858284177) (lf 9002866873271107174420) (lf 114912858284177) (lf 114912858284177)) (lf 1657385142991847472)) (node (node (lf 99516071190661) (lf 13691543628) (lf 99516071190661) (lf 99516071190661)) (node (lf 105565532881064) (lf 123158724870216) (lf 105565532881064) (lf 105565532881064)) (node (lf 794713) (lf 114361155321906) (lf 794713) (lf 794713)) (lf 2089087)) (node (node (lf 10551960982613777399830) (lf 7600959357463881646096) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377247941) (lf 1071972720931880998) (lf 125908377247941) (lf 125908377247941)) (lf 876645) (lf 3359007))))) (node (node (node (node (node (lf 155655) (lf 3522847) (lf 155655) (lf 155655)) (node (lf 12819095707) (lf 10200776728) (lf 12819095707) (lf 12819095707)) (node (lf 8412670170696942895236) (lf 134154579509296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 843843)) (node (node (lf 79791760605869320014209028) (lf 3391829) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31338833174537) (lf 13422362652) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724082829) (lf 9002947931467330224136) (lf 114912724082829) (lf 114912724082829)) (lf 1049465172316979368)) (node (node (lf 113809185431687) (lf 107212048400400) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416572945) (lf 7822338313941447966760) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085524113) (lf 6789149506826970382372) (lf 123709085524113) (lf 123709085524113)) (lf 16846332147)) (node (node (lf 954846693886673028) (lf 14227767363) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576115755) (lf 13691224140) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272277) (lf 114361557975096) (lf 15101272277) (lf 15101272277)) (lf 115457101795695841518534718))) (node (node (node (lf 872488965) (lf 3326251) (lf 872488965) (lf 872488965)) (node (lf 123158188507288) (lf 98966247473176) (lf 123158188507288) (lf 123158188507288)) (node (lf 57729259970569) (lf 15973638254) (lf 57729259970569) (lf 57729259970569)) (lf 1990819)) (node (node (lf 7379382255801213173892) (lf 3539297) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168335497) (lf 113258019799068) (lf 101716168335497) (lf 101716168335497)) (node (lf 8707854109071898132620) (lf 9395634188) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16846282987)) (node (node (lf 26939175837705) (lf 1144021517937393688) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929061900174174208146) (lf 102266661453876) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102762974726248130400632900) (lf 7674728330355460833316) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727329300565)) (node (node (lf 1253401) (lf 1144024269602144328) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 954868682440998976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810587) (lf 127556503011396) (lf 1810587) (lf 1810587)) (lf 3162371))) (node (node (node (lf 13221601413) (lf 3162431) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414891845003001860) (lf 139648178307096) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119310502109321) (lf 630578717843881992) (lf 119310502109321) (lf 119310502109321)) (lf 16443613413)) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 12550774955) (lf 102265185058846) (lf 12550774955) (lf 12550774955)) (node (lf 8191291231262545068174) (lf 7674584203072756809742) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 130307833036972)) (node (node (lf 14026940557) (lf 11275624488) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 9371783757939645825076) (lf 99517816152213) (lf 99517816152213)) (node (lf 680007) (lf 101166478721066) (lf 680007) (lf 680007)) (lf 17114783975)) (node (node (lf 14563877013) (lf 86871082516496) (lf 14563877013) (lf 14563877013)) (node (lf 140200551866527) (lf 950360685974847502) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389369941) (lf 9003056057440805912656) (lf 8389369941) (lf 8389369941)) (lf 3195149))) (node (node (node (lf 11208417415) (lf 3424585) (lf 11208417415) (lf 11208417415)) (node (lf 1324080283297005574) (lf 864777994168942620) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 13893214411) (lf 747672308155727880) (lf 13893214411) (lf 13893214411)) (lf 16040911047)) (node (node (lf 112709673787525) (lf 3359103) (lf 112709673787525) (lf 112709673787525)) (node (lf 129753983254668) (lf 98967321215016) (lf 129753983254668) (lf 129753983254668)) (node (lf 6510223437) (lf 90169885884436) (lf 6510223437) (lf 6510223437)) (lf 7449976913)) (node (node (lf 15944596496389) (lf 954870335466537012) (lf 15944596496389) (lf 15944596496389)) (node (lf 4362543157) (lf 123157785346106) (lf 4362543157) (lf 4362543157)) (node (lf 1826967) (lf 16375513136) (lf 1826967) (lf 1826967)) (lf 17114816747)) (node (node (lf 12550627475) (lf 113259361976336) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 1044957720103157796) (lf 1630403) (lf 1630403)) (lf 1826975) (lf 3408153)))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 10671562897) (lf 1143997876691763224) (lf 10671562897) (lf 10671562897)) (node (lf 6912811079) (lf 14161477688) (lf 6912811079) (lf 6912811079)) (lf 1925349)) (node (node (lf 92919001325703) (lf 3539285) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786647049) (lf 15033171996) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301381) (lf 6051171644292049518604) (lf 121510062301381) (lf 121510062301381)) (lf 1925227)) (node (node (lf 13892706443) (lf 107213927677976) (lf 13892706443) (lf 13892706443)) (node (lf 1369129474381381648) (lf 918833291573428276) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1008921229187940496) (lf 828752495148138532) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16846315699)) (node (node (lf 1237015) (lf 1335420) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957843482) (lf 14228095060) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101272217) (lf 134152767569976) (lf 15101272217) (lf 15101272217)) (lf 17114783983))) (node (node (node (lf 1409392645) (lf 3162419) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 7600869289869380583448) (lf 303139) (lf 303139)) (node (lf 99135754527523827993837576) (lf 1062965523287736382) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 7047258181)) (node (node (lf 7379454317793767399556) (lf 3260771) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128105521160357) (lf 6641584558137745408030) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535523139599) (lf 1062926485121531916) (lf 44535523139599) (lf 44535523139599)) (lf 15772246187)) (node (node (lf 10035389073414974177288) (lf 548892) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638579221) (lf 113261777895476) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307415701) (lf 9002947946860493013028) (lf 119311307415701) (lf 119311307415701)) (lf 134705544077493)) (node (node (lf 10330428896601853558792) (lf 1008919579315667022) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823350956063) (lf 950340894362599432) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728715) (lf 129756331606096) (lf 1728715) (lf 1728715)) (lf 3260675))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905692598437) (lf 8264979098121896673304) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035209) (lf 6124958618387998687240) (lf 128107132035209) (lf 128107132035209)) (lf 16443547813)) (node (node (lf 15944059559947) (lf 3449251) (lf 15944059559947) (lf 15944059559947)) (node (lf 129205167038635) (lf 113260301500446) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 936826793187737614) (lf 1712209) (lf 1712209)) (lf 7449927759)) (node (node (lf 3422724115) (lf 107213659013160) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025317) (lf 900818889842688052) (lf 134702591025317) (lf 134702591025317)) (node (lf 581655) (lf 11945787440) (lf 581655) (lf 581655)) (lf 7852597305)) (node (node (lf 14564139161) (lf 92368640737296) (lf 14564139161) (lf 14564139161)) (node (lf 35738356228145) (lf 950360686377500692) (lf 35738356228145) (lf 35738356228145)) (lf 8389369885) (lf 3244303))) (node (node (node (lf 13745036271623) (lf 3293515) (lf 13745036271623) (lf 13745036271623)) (node (lf 11342766215) (lf 1144001175226662940) (lf 11342766215) (lf 11342766215)) (node (lf 8634004080183119200394) (lf 828737101985349640) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9076870068535266164902)) (node (node (lf 918813498284261508) (lf 3473791) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819193999) (lf 109962437656616) (lf 12819193999) (lf 12819193999)) (node (lf 53331750363153) (lf 9002812830075578630164) (lf 53331750363153) (lf 53331750363153)) (lf 7449747505)) (node (node (lf 46731190509573) (lf 12482797626) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362543145) (lf 112163071557696) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002143725928598) (lf 1062963868517138480) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1144052310303654074)) (node (node (lf 1279038238836817932) (lf 139647641436176) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681079912863791333380) (lf 950357389050527782) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1585320401457348696) (lf 3522841)))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (node (lf 15100797073) (lf 7379409281792660979736) (lf 15100797073) (lf 15100797073)) (node (lf 15503794375) (lf 14161526846) (lf 15503794375) (lf 15503794375)) (lf 1925351)) (node (node (lf 110510650499205) (lf 3490139) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727112224777) (lf 927843783054671900) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323533) (lf 7674485122781442850828) (lf 130306155323533) (lf 130306155323533)) (lf 7449960523)) (node (node (lf 7600770206283894702214) (lf 10939990040) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11289920812058490978322) (lf 13691617356) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 942163) (lf 97867541135396) (lf 942163) (lf 942163)) (lf 7852679253)) (node (node (lf 2080563219) (lf 17046683715) (lf 2080563219) (lf 2080563219)) (node (lf 138001528610987) (lf 17046683772) (lf 138001528610987) (lf 138001528610987)) (node (lf 761883) (lf 8707908139066776682552) (lf 761883) (lf 761883)) (lf 140204310388927))) (node (node (node (lf 4630683653) (lf 3309875) (lf 4630683653) (lf 4630683653)) (node (lf 1351843) (lf 102264782405656) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 1062965524495695952) (lf 128106595147973) (lf 128106595147973)) (lf 7315693605)) (node (node (lf 2885804043) (lf 3285391) (lf 2885804043) (lf 2885804043)) (node (lf 1044936279962468516) (lf 98966650126366) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100948774286038799349235726) (lf 114358605185036) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8389501029)) (node (node (lf 79724190736521) (lf 116561319460892) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412501) (lf 139650057355316) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406084) (lf 1062940778772693030) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1103514964915290292)) (node (node (lf 10330573028832560971784) (lf 6641512492847125954576) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575611) (lf 950360685572194312) (lf 12953575611) (lf 12953575611)) (node (lf 1663131) (lf 130857453863016) (lf 1663131) (lf 1663131)) (lf 3350935))) (node (node (node (lf 2617368583) (lf 3522881) (lf 2617368583) (lf 2617368583)) (node (lf 125906229502117) (lf 7822320290746845429784) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560226109437932765320) (lf 8781289765007005958152) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449944167)) (node (node (lf 9887580933094851559428) (lf 3219847) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130303739125925) (lf 139648580960286) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523155985) (lf 129751902421006) (lf 44535523155985) (lf 44535523155985)) (lf 17114718443)) (node (node (lf 12013707411) (lf 112163273670732) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319140) (lf 8265096207105371308084) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1827033) (lf 1062950674377408560) (lf 1827033) (lf 1827033)) (lf 1693418338057388088)) (node (node (lf 2080612379) (lf 6862999522521609830416) (lf 2080612379) (lf 2080612379)) (node (lf 175926222979120) (lf 1004393987374891044) (lf 175926222979120) (lf 175926222979120)) (lf 123160135106764) (lf 3457297))) (node (node (node (lf 40133852209157) (lf 3457357) (lf 40133852209157) (lf 40133852209157)) (node (lf 1384489) (lf 92367298560028) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 1044909887320358920) (lf 44535388872717) (lf 44535388872717)) (lf 860233)) (node (node (lf 1171471) (lf 878285499884830736) (lf 1171471) (lf 1171471)) (node (lf 16040583335) (lf 123156577386536) (lf 16040583335) (lf 16040583335)) (node (lf 123709085573325) (lf 114359142055956) (lf 123709085573325) (lf 123709085573325)) (lf 7047094321)) (node (node (lf 99516071190675) (lf 12885450816) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288703145) (lf 12885917760) (lf 106115288703145) (lf 106115288703145)) (node (lf 729173) (lf 1071986461069115440) (lf 729173) (lf 729173)) (lf 1711436586065690716)) (node (node (lf 1279072873654419468) (lf 8265006115321614434320) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 112713432342661) (lf 1044951123167608870) (lf 112713432342661) (lf 112713432342661)) (lf 1843417) (lf 3473693)))) (node (node (node (node (lf 1597579) (lf 3195179) (lf 1597579) (lf 1597579)) (node (lf 15101075609) (lf 11543969816) (lf 15101075609) (lf 15101075609)) (node (lf 1646665) (lf 15570108499) (lf 1646665) (lf 1646665)) (lf 1990891)) (node (node (lf 110511187435657) (lf 3440993) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999369) (lf 105561438289948) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306960629901) (lf 7674584201973245181964) (lf 130306960629901) (lf 130306960629901)) (lf 16040960235)) (node (node (lf 44531361898509) (lf 918841536568459288) (lf 44531361898509) (lf 44531361898509)) (node (lf 133603213598867) (lf 1409148) (lf 133603213598867) (lf 133603213598867)) (node (lf 1990867) (lf 114360215797796) (lf 1990867) (lf 1990867)) (lf 8389566549)) (node (node (lf 10268893319) (lf 918844288233209928) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372998078634) (lf 918839885421969472) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 104576584825608356753915930) (lf 129755123646526) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2080960))) (node (node (node (lf 11074084997) (lf 3277113) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 113259898847256) (lf 1351717) (lf 1351717)) (node (lf 119311039013061) (lf 1071986467847127148) (lf 119311039013061) (lf 119311039013061)) (lf 15906709733)) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 7527082316872943042590) (lf 1400875) (lf 1400875)) (node (lf 131405666967751) (lf 8707800028486463782924) (lf 131405666967751) (lf 131405666967751)) (lf 130307497500845)) (node (node (lf 114908697059465) (lf 13087522846) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987297813) (lf 7600896326860307644468) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 127554489745446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 974963)) (node (node (lf 12416393367) (lf 9663905808) (lf 12416393367) (lf 12416393367)) (node (lf 17114341567) (lf 14161117196) (lf 17114341567) (lf 17114341567)) (node (lf 6510321741) (lf 134156391448686) (lf 6510321741) (lf 6510321741)) (lf 3211529))) (node (node (node (lf 13355786375) (lf 3227973) (lf 13355786375) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 8265069170114444247064) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 90169080578056) (lf 1663051) (lf 1663051)) (lf 16577798375)) (node (node (lf 95117487743115) (lf 3441021) (lf 95117487743115) (lf 95117487743115)) (node (lf 129753983303844) (lf 7600923336363444011038) (lf 129753983303844) (lf 129753983303844)) (node (lf 6510223439) (lf 8560226076996030562318) (lf 6510223439) (lf 6510223439)) (lf 16040911055)) (node (node (lf 7748434236364146507923) (lf 12080930868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296204436) (lf 109963645616186) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1728711) (lf 13959299120) (lf 1728711) (lf 1728711)) (lf 8389615723)) (node (node (lf 3959676955) (lf 102264245534736) (lf 3959676955) (lf 3959676955)) (node (lf 1597507) (lf 950363985986175012) (lf 1597507) (lf 1597507)) (lf 778271) (lf 3178773))) (node (node (node (lf 40134926082057) (lf 3440975) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241189) (lf 837768490630152220) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827885064449117683724) (lf 114358336749576) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 128108608430249)) (node (node (lf 9961376916589078724614) (lf 13087408144) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130854635782310) (lf 7822284270745919422504) (lf 130854635782310) (lf 130854635782310)) (node (lf 123709085573265) (lf 9002893894868871446548) (lf 123709085573265) (lf 123709085573265)) (lf 1657384043480219696)) (node (node (lf 117108257235077) (lf 13691805772) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565532881048) (lf 13422788680) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510288921) (lf 129754318340146) (lf 6510288921) (lf 6510288921)) (lf 14093884496544902529118)) (node (node (lf 10551960982613777399822) (lf 900799098633388048) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111747289221) (lf 14161362986) (lf 117111747289221) (lf 117111747289221)) (lf 942181) (lf 3408159))))))
set_option maxRecDepth 524288 in
private def p28555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a1a78dc8dd11953a663908e989e331fe445288e2910f1d743a085130aee1c7c4434f178ec23c5639087749e273b943a8439f873e07f2788c5a50b4e0e82787c5131e1b1c7c2954f0b8b9e161438f8eb29e1307f473e83d49cf739ec1e94f0782c207ca782c58b1d9d221e2958887111a237445288cb11d6238c3a8877f0dca1dc2781cdf711953c063b08e9a9d1f1d047474eff8bb215f42e08e849dfb232c3aa48919d4e23222a9c8e91122154a77dc7450e8e18aa42bc85910ad23be47788819182220277cc16b0e3e3a3277bc07b03693bd618683d69de705ac0d94ef18afa170c2f74eef8f023aa42f7453b830214ea776c5810cee1d5a2f5c57b09da17aa775c51f0b753ba603d8c7e9dcf03040124ee58a9a10c2744c16903e539d60eb875d076207cc73a8e889dc7170c7514ee1821208b276fc6cb06053ade427885511d222943fe88a31d6e07f2730c51b1cc13b767518193114e07f4403c859100d3b6e2e1857f1d4606cc76cc89f1daf233c3f44e7f9cfe07f273dce7b11cd3abe75787fc9dab1d9c3b2862a9da7147c3b287109da317943b483c70f313b3e28d85d50a753b3628d853a9d970fd429b4ec98a3614da763c8a511453b160ab83209d8707740f94ec183e63afe3f987e69cef075c0c98e7703f9201640281b29d7b064c74f40af87520f4a056c0ad001602ba75dc7fd11d23ae642783d29d6f15142f74eb58dae1b743154eb382d63a1e2898e869d631d843ba4ead8bba3ab2757c8e911353a262ee8e889d5b17bc44d88e91d131ff44738e889d1b15e42898e8c9d57228c45288549d53226c753c8e911cd3a9608d81f09d3307cc74c87f89d4715fc2f74ea191ba236a74fc5df0756077c0fe4e9d91be22242954e9b911a3a6645288e30ee93a5e4438e9591ba2192749c7751bda374a444c8cf11113a4628985730a5637e46e94e8f8bba1d7473c878111b623744754e8d8a5606cc745c88711ba1f9a744c1fd0aa21e02743c52b1112233c3fa81f29d0b1dd42f78ded9bda236a741cdef03e51fce46e87f29d03228c45288d29cff0f4473ec7fd1cf723a44274e798eba1dd273bc1f30ffa39d647487f0848b00e41224e738baa0fd429c4e7186e216140da48138106204c46a87bc9cdf19b4335856e9c9308e43368e489cdb010c0794e6b859618aa734c8d31ccf22943f640f58c9a03d2729c6410d0903d629a873a81e303c400680f4903f08f43868e5304e90c9e11e83268bfb1934399426b8d32398a121c057045e17f413585fb0c06090c72d8e628bfb08bc409881511aa235c404881f048617f47314e6580c215ba193c15706960c9a731c0b7058939862e8853a9cbf0f8423c83f29cbb11c406c4e5b903a2022430c89910c1127e7178808891b123424f85ba9cb3126c2dd4e578832009272ac3e10a4a0fc2729c017065139461d58ab69b9b08f46e64e4f8162047406b4e4d8b1215ba725c63f0d09392603482749bfb012c6fe4e4783d2079c0124e45876e0e72721c05100491f1e46b87c68f4f1e9c00442698462196c1344e4183ce0e823d4c7a9001138fe32586c2916b231c45a440987ca12742044e3d87c218e429283f29c77126424485ba905f1f7c3f7c8d5105d1eee0da87bb0fdd38e62da84a69c6f01942b74e3587ca1022719c0690add38c632e86869c5f235440948b3846e01343288260902f197434247ad8f5a205a3dbc60b0f6e22ca261c3e700ca130c333841c9c5b07141bf4e2b8d8238a635086a30b75389e38487329c4b205441ac8d7103d0c4e0a783128f631ec441a4e23903a1f12710c3e5009a19442024e1f87ca013432884069c3b08c4134481d91aa207270dc8151063235c41844ab80a209d2252c4ab0b4612923e5c8990f9538663e488ad918e217a193c709064d203611b804d0ca2097a31bc8c7101900d631b803504911b263d688ad0c151b1e363860f0d91385e119805704d5385647487fc9c27190c34149fd8e120d2439b49fb93fa13c427289fa93fb384c4fd84d513f9384e27584e3175128061b78371143527ee50084db13f5117602a845c9c230aec15a86450d05383e06485ba9c1b1c24705c6410e61031e06385ba9c131d043ab8e0787aa233446788529c0b2344701c8c110d11a3633b8abc8d171a34306868a9c03178428d85870add365e142827918c511162f084f708ce131a21bc445086e15ba6abcd570dee1bd46cb4d579aaa1bc46ab46a78d4e1b8a6ffc3a50ed71db43b5862a83c7377410681e30049117632c826c88af11742ac84569bfb0f9429a864d08111aa63c887a28d4f1aa435385ba9bf716440e94df9913a37de46e88869beb078c0654df383e2222446787f49be3170c0f885ed1bdf1fcc6f6c8dd113937ae230847c88db11b426648838bca15bc3c485ba8f2b17942b787950b751ee63dc88829bd3087c5334de786f606040e94de58bc6105423384f5098d378e16383029bc3178427d84150995377e20a85e109f6131a478cc6718de0a2463b48058ffa23a43f2439f8f02201445288f0873b0e7c2dc839c9bbb06840f0820c9bb7093c34082b69bb319043414dd786ce0f426eac6eb0dce36d26e9c5d90ae616f42f74dd18bb213cc2bf85f29b9f15fc2f540c1817a03042dd4dcd82ae0c9264ec22f0489312e64e80310056312a64ecc9d004e31826e5c04301dd) (q (ReplayFast.packedGroup 6 0x1f7e3d387de9ecf013432882629e8b15342154ef18cee1d6276dc86710e619dc215854d0ead3ade23084b49d671fcc4574e938b863e9a748c47b0b321dda73ace7501b13a2635984a69cef1b4425a4e758f561f22731c41508a5397e0b08ece9be300f402085389bd3017c2b74de789aa1ae423d84b51b2f21ec43848e98bb63e8a3eac4dd0fa923762e48f6691af170474948d58b9e39d2467c5d91db523362ef8e76918f172475948c58bb23ada255c2390955078e2f381e2918317646f848b783be3d12458c5bd1d2122be2e78e88848b18f412248ab8bb23bc2454c2311cc5229631a8e5e91330a0c6cb4313846a0c4a22ec28b08b900d61178034912f162c6f34859842637a20ffc5df03fd099e11882668be717642f94317846a0c5a18ac23506290b1611982c4858308cc16042c384660b0a1f7c3e107dd0fc61f083f087e70f841f94249845e092225bc5db096d14ae289852a8a4f144c29345f18bb217c23c0c5dd0f0107ee2ef81fa8403177c10047838bba1e0a3bfc5dd0efd1e1e2ee8786897b176c25e44bb8bb612ea25ac5db096912e62ed84b8848f08bc1234241845e0902422c859108920f642c883c8b3f22942cf47f9914a1fe2435c8a510d51eae46387aa8fc3231c3f047c1918e1f02437c8d710dd1ea646b87a890bb235c42e480b91ae202a43bc8c110ed1f5e46087d682a3233c0a84873919e23323eec8dd0fb91ed646e87b490db2374439483b91ba20ea381c8e90e05218e474886c908323a4420484d909a218a232c89908c91f4644c87d08f8722643e1483f916e20fa3f1c8b70fc5225646a88948f4f23543d3484791aa211a381c8c50e05182e457860a912b22a430548939162182a437c8ab0c15167e44b859e90db224c2cf47dd912a167a232c86f08c91f6e436846482a31f740a847b58fb60542004c7b500111ebe3d780088f571eac0044fab8e823cd63b181df1e693ea632c826d846209b22f5c5d90bd507f62ef81fc9f4f15fc2f6c5d90bd93b2e2c485d51d951e162ee87849d8b08f4762481f8cd6207a71ec0371c7909ae119826a88db178c2364263846e098a130c23704c110061f28400880f0f9420347118a3e1c420afc52102bd097e11b825e84bb08dc12e4275847209d229fc51b0a7d14e628d85388a7b146c29e446f87d211ba201c3e508053e9605e8dca880b0f9420244c78bc6131a20ec3e7083913262f184c8898b178c26244cb8bc6132a266c5e309991e662f28798865308f41944325847a0c92190c23d06410c8e11e83229da71d147694ddd8bce3772106c5e704193e8e0fd859b096d373e2bf85d9036a3b646e747bb8afe374c3dd88a69f4300ec0524f9f8c821cc47cec6190d0910be33e842e9f37178c20a856e9f330cf419f8d189f2f0fac7cac6b309491fb639587ec916b0c2c37e485f916a217a7c9c5cf1d853e4606684a29f1b1cac7c84ee391c621e645288788fdb144c2e787ec9d4722344714e959d2a21ca74ec1d703e53a16322868691471d742e7877490d3176474247ed8eea05c474e47eb9d2e10aa3f4c5d91d46228c44f88a5119e234c3f48f7a8a6f1764771442f8a3601fc2c283731f1a15442a681b50fd61fb446088a510d2234c217875907d61c4c29b4f0d8b0a173c7864f7b8b0a0dcc03f867d1ef53e462e78f668bdf17642f74f8f8ec23bfa7a2c1931e893e3628d858506e619f47c687570a9e234446988c1114a21a43f6842f035e0fac0b085389f1b16141b9807f0cfa39a60da8e690ead3e2e23385d309ee12827c4c7410eba173c39087551196236e46e88db0ee93e1e46587509f0b177c0c981fc9f0717240b58ec29f0313647b74f7f82c23b323fec3ab1cfe15143fe4867919e219a7bec8a71d861fee42c87fa9ef73dc40da48e791d2177447387809067231c4194f799d021d5a756c5c30ec607741d88ead0a8a150c1cf47d580fa1f527bbc0cd09013dd607380248a53144c2944f539ea60f5a7b9c1690b921c947464f098bbe3c223fec5df07aa213c42988e9119e1ff446681fd1ee315443ab4f4d8fe6214245cc8b90df91f567a6813310ce233c3ea4f6f881a10c2791c5cd1e453db637f88cd119e22f2743c5c91d0d3dae1f6842a9ed305c40f94f6782e23a1a3d9c00911321eca7b2c5c303ae3b762ef8edc9ec7064c0d94f6183d23d7e23585ba9ebb03340a54f5b80f206d27acc9d301a62c5a7abc51302c214aa7a4c8cd119e3d22446c8a511191f6642c87d890f723a443d41b789c613ac58c8467162d06be0db8545035d3d562ce859503e53d4e0d98f519dae214a7a7c5130aee05c439285c90a553b2e28d8eca9ce7146c7394f4d8cfa160403e840d09ba10c27a5c30907ad3aae2ec8ef11d56375a45fc8c1117d3d2642983d69de715e477948f19a6a0a7c4784f479146229442a83d69e8b1d843a08f349e8705ac0f94e7f8bbe39fa29dc51b0a753d063aa8f1b9e36236a73ec3ab03260f4473e8e9e9e7f04543708de09e7b375c78b8f3b9d42214279cc5cf02d23a2479bcebf03653cd61d8839f8bba0e7a799cf030ea93cc63ae8f289e1b144c0b58f0c9e5f3cac1ac8f2d8e5a1cbc3154f2b830605ec0124f298e423bfa793c67708613c960ee8e889e47034c0f84f2188ce16ea777c5d90b821d7477748878b8e221a78fc1ad02653c760b885c90e4a) (ReplayFast.packedGroup 6 0x44a63238732a24f161c2e891219d92448476651258e66193429c51239d9a3b240ab91218096061288fc5a50b4e0e8a88ec2c705bd22463aa88910efd446e286850b1ce7162473951198b12116a123c6db048d445e02180470a7140b61d1902d0739445608181050049444e04a808b0049098e0228262a22315fc2f7510f8c220c8a886c5b50941442e0c990b2820f106c08384c6a21318c464e849f04d9441e3268458a20b003c1924fd58e5622c22dec5bd1fa9440e36d83ee9f6b07847da51018eaa3c6c3bd50ff858e0b8a004c0d1001143f644e85369e6f05a42e18f371e4943ee260850aa1f300ec07750f78aee3c7287ac2c7073943ce1ce90f183ce0c927e9c70f06493f1e0d18fc69cef1394230840d1ced3dc627284611ee23f4a52bc5770b02295a877c19314c943b63a08a929e671c7c7994f8583ae3e12875c8730ead439e35c90e6a1d3034c2e681f4a1cf1d843bb4f339e66149a7e8c5c507da3f42872c7211f1d438e2cf88e29fe310347f850e18ece1e627f7c6370f913c062bc85c70e563c047f750df8e421c7c5ab50dd82a6069286dc57d21b520160c988051f093fc603d8ff0a1b715dc2c28a60a1b3198432f856ea1af21b42404df99bf217b2131c64b05b6098a86ac74113dd434e7518e78a1a31c944ee50cf8e822e42866ce810bd9432e2c288731dae1d5c2a881b2a1930edc863c2c70745431616382dca1870b3c31550c18e3e2cd285fc1dd0b9e07d285ec4f30be142ee2be88c0a173170c2be90649d3b170c74e50b782d2233a74dcf0d0eba1c7c74d4df991ce226a0c6cdf91e9d06260c6800f031142d627480d3118142ce0b588cea16304546f250af8e3e1d52850c5c92142374a855c71f0ee937ce6f98b1a9faf3a843ff4df3962642ac6f98a789f47064c0eb857902d61724745852b110a223c70a87fb1d4a07ea6f9ca1f043208844e98ab5163e064c0eb8df31e1a3e8c08d8fd6909b05a41b588ce8013034c06783ef109a0022076c04501d942b606280248fb71b243ed50ab94f242ac58d406f8f6e01bc00450ab963a2c7c50f90a99ba622746fb8f0c912b225442d50a785da1e6271fc6a51c7d3a0e0b585c91d0542967c990a39bde14da850c89d0fe63a72741ce830a6d427e18d862a9eb70dcc7ad509d87d216ea84dc64f0e61426603e8132a12f16f42f650958ada0832849c65d0c8218aa848c06d0569423e33f86810c55423613782b4a117191c844c69f0c55421e449886107dd42163b483a0a1071d743a087710ea21b943bf508186e619e43ac503981f240e425c507f85a60e8a83ec0f9025d41ee07c81fa902322b41f746db909a204236ac6db0daa18aa83cc649080941de0eb81fca0eb10742b74fd18a4e3f442414deb8b8a37ac7e88526a0e73c0c3a850718ec2218a837c73520db1cac0b88cfaa0d71fc470a887b207f40fc0fd44458836044c2224fff83f60fac7ff87fea0d319046ec90678c321cca200c64d080121161c6884511c941966f785eea0c71c1c39950618ed21e6282fc4150989417644e8fbf8fe63a847df505b8baa3b3c29c871307d63d1282cc5990901415e43988671e8941564718ec70be1414e2308862a0a316dc253504f881a3ada7eacfd50a5541362038649094d412e1068111821a044401246938d26218a789c07d0cfa3c4a824c26f00d5411e35984a8a08b15642b581d29fcf219c4398fe6a087194471a4e0d86aa38341af50419102228281fc54f096d40f62698eb6a0770bb416882b504a2009281cc59b03f540de3658798a06b017415b503387d61c4c76450319e6614aa817c047080940b63878dcca0573a8c3b85029896a23bc3bf4ff1832603e40d88ed71fe1409e20680f9204a3fc2745ce8b0a5540964338430a04712042cc87709fdf171c0b6872b0a5510ce1f581610a7110b62c187130a7e0fac2198fef085940862fc822ca03f0334254501d890221dc3fb501b80b2029a80cc75d201b1d048065017814e405600b81849eaf1c4c7ab50138eba1dfa808c36b0366403e2a88754a01b1b443bf447d8b3611f2805c5990efd402616883a2a00f02741fd8454a00b23ac7508fac9f1316141b58f88a0071d74800c7410efd3ffe6fb85269ffb07941064ffb807a029a65fc6b9197d3fe600d81849fef19046ec8ff58c321cc27f9c6e109913fc6400887f11d13fbe2a7874f03693fb63b18feb8e821e027bfc7131efd3fa623584a29ddf1d047774fe78e3e3f9633b8f129fc70f241064fe188d216ea7ebcfd711093f7e08584c89be7173c0b58df31e193f760c981d703f53f6e2de871f1ba637e42934fd98b8617bc0eb889b1faf38540fd4ea99d5217ba7eacdf7113a17ba7e9c3ed0a5211ec7e8c87711153f3e44e85ec8fd717141f687eb0a513f3625a86f90f731ee44614fcb9f7a1e627e4c40d1e4d3f1e0d080249f8b1d047e1c75d0f013f062db84cc9f7f3d543ba4fbd8d9612ea7ddc64d08093bf678185268e77119c26247358e76184439a4e8d8af21c7c2e3852b1d1a37dc2a88efc9f73166c25b4fb78b7a1c7c2f68df90a553ed60d0815e9d2f3a5c2164fb38a7e38841af4fb18f66224a7d7c64308093dc637284b49de73b5c43985851ee23bca7d6c5cf1d613e8e2c2816b1e1a3a2e74581b09e8b3d143a84ef18d721be276dc8731db63bc41f587130a7d))) (q (q (ReplayFast.packedGroup 6 0x40d415e523d9bda3ac291dc71f0e422cc291ccf71049640d681a80a69fdb0ec47f652378afa17bc44f88731dae404291ac05d015148ce3278732a463191c870d16b21c21b02707c5e50ed2383c1d1522f80f610b27d9cecd0b123eca916c23706a948ae04e8251056948a6129835ea44f3d8c76c9110a33b3c6c3a94f3583263cd256ec3ab16d52b5e8ce8ad715b93cee1e88e7f10a216747508f149c133cec1e94d9b8bf2366a1eac3af07aa151470447fd83be1ff2912ceb50f3141662fc8d729e13077c1d58f0891cf1ddc2cac59520b10f563a083af07aa3c24427859d11cd488e39092218d721dca90fc5f91abd48762fc8dae9b2717e46c9521b8b0a0dc43ab4bd98b0a2f6290cc5f91b0d2e9e3a08b78969b2d34390871f16952d365a68725174d485e1f3851d0add485606f80e500493bf62bb8efca4270c64908c19b02bd483e0cf806aa41b106482451e3813e47cc8f14ad787562b5a905c45b08aa24d63218e348c1724d449b8024810f24c44968024810b1ec43054001810a000404347538ea6150c3ac4efd9dfa1d62838c1df20e140ae2bb902aa4130d7c1aa8709065111b6087846ca40f24f449f8024a40b0eac4ef52038e8a0c92900c6b90cee1394230840d1f9945e61d68a92a2bf3a8c29350e782161b842654e058eb238142154ad7875a2b5a6abcd5722bd42062e590e69eb716147ad50078b0a420246bc72b11ad3dc61bb8f709fb7190440b4c8b852a322a19ec33d22f1295e2c490068f6b15cc7ed41518a320542381c5190f69145e28b870288cb0f8c23241bb80b606ea079c0bf01e522962c28a56848b08bc1224887806622922eec5dd110d47562c391d49fd71d8c1d68feaa3ff0c6c76951fd86220e4415f82e29df3173c77c51fb8aee1fb2850c171214147e675d81fea3ef17ac27688a1117e1bfa726c51b1c9947d670a85df0ec23a7c0ef854b10c5477602f84390839379e23085cb1bcd47368e6835ea12f13a424191dd212d1fb67c6859d0fd947a61f283e70c36184c2c491e8a3e3362c1988dbc92b747c44ad51f38c36184c34251f18d72255a8f7c5870ba23b228f6c3e507d2174c28284a0a3d70f941f3861b0c26163428391e988a6115405086849a8736446b682811a85479e1f286250c26162c29c8ec903021cca8f2c76f0b7540ae38f902aa3b719dc48e489998ce476c44c8d0d051e31b28f1c3e507ce164422c51e187621e048efc55103f90e561ca85baa3bb21dc45051db98ce31dc689827d1a6947667498def1e493dc612582bc83670dc40d947eb881a17342c183ed02d614a43f5888510f63dc2815c5c7205614aa8ebc2c705be0d241ce51d58ba214e2463c2c704ae0b723bdc579118d1dce3b985950ef53ede2be8fb6a3a32c848e88ab4a3a70e8c19451d187622c428e7c35f0c8e47361aa87090e61102602386490811472e045908ca3932bfc38f8b02826b01b409a51c78d6218aa22ec23108b9471634f8300a333466441051c39cb645ea8e0c7c1104146fe3f08820a37b19141588bf9807e097a155c2ab17f146ee3e1880ea35b16b42d590c6a3370b2c16491ad233546e63318684a337466c13a51b7859200928dac66904e946ce8b58302a363113c05451af806202c47f78248a35b186c1398024a357198c13a51a980ba016418049f383ba3c2a4e6c9cd075627ca734cac916f20ec45ae4c059cb609225fcc66317db017413a4be78d2a0b125ecc1931cd12f5e5ec8be717ae0a445fc4be7850a09e45f34bd997b2301413f8bec8d3b046c02980808d371a6c34e90e30ef1469e415863722f5469608c8224a347107c28451a1847a09bc8a886250049467e13882b6a33b0ebc1d68ac69fdf3fbc06b519b803218aa582c3b1160946663d68e1ca32f1c044198316a32b01548c25193816e0b128c8c6990589463e08c80eea31b17942f0879ca317015c8c2518980ae09b28c3c8091c5e099a8c2c65b04d9460e35e862aa30302ec08b4fa980ae3ea28bfc1d70b8607c284bc573212d45f602c8116a2f700c4120517986723492645c291052e31ba0ddc1bb21b9322663b8c8b0dd232228bbc06900c6131a8bace21080a010415e5173888638828b8c0b3058945be3848324a2db18646ec5139807604dc89c4ba989ce137c2768ba8a2d71a7c3605169898a133409f850ea2cf11243218041080d41f626b907c9fa315d47e851658af617ca8b1c5810cee415a8b0c0410c861124202515f9b26354c3798d9081e70b5402280f2926719dc499515d86d20dac50d48918e8222428adc32906b9456645f88a0a293107c3414c6798ce0a44142829d18b1319e8a4829704fe319a8a4d14918b5455e00780eea2ab19e4572515386be45460ab8328a29f003400d8186a29b002c00b8186935f00fc325825e9347268c27684e7133d268e4d184db135d3d667ac8a78907b1c9441e4fcf8fe63f3a41ecf4f02e2223c41e8340a19b43343ab514b811e00928a4c28b1a09451e2be86791ef217ba8a2d0a31e493cde2bf8f3683ef010c0c541ef83de165c0fb51438cbe1d228a0c57d0bdd44fe25c85930bd944f62df85eca277011c89cc0bb01dd44de3898ecaa26b02fc0775133809214fa898c049009a14e2897c6150022189c0c287331d99435e86b889c836716140d9512d8b3212d2895c5870ba2448c3848dcd2249) (ReplayFast.packedGroup 6 0x227c9828edaa47f043c91f5039a6f640e29c1c6e1171140e62709038a6fb03e49be538186e6451a9bfc06d1ee13f9603d8fe4a6fb40e49bdc54f09753a260668e88a6f31c7c3a853778dc24dd623384f520bd3bae315876b1dd54dce230937181f240fa89fc8031c2a220444d913e9e071c947a78f030ea54cde2e193370bd947de33b91f6a0cb170c832917ea0e741cc2954ee78ac6067c773536f84ca1b2c180418d831a374a9b6d0d90d094026723900900493dce0c98f72a6d705ac74e53698d963bec3cc4f7386d63dca9b3c011004206122ffc5ff06294d96766853f0b1238829b1c3ff0a7d10462088fb0a6c3192471a535f8092062a9aec06d08614d6e074902ea6b3432c429535789da17ca9aac651080d4d4e39e8798a42705dc909535182c223029a7c2c705f94d362c8817f009d4d2e7838ecca693075c0fa4add875e2b721eac3090cf20f528acd1590df94d1e46283d0a68b1c4c730534384aa0b729a0c28323294cfe20a90e6a07b40dc81e533d847a08ec1ce4e7d86e239f45af533b9c06228299cd2f3266f22743f98e9ca66b3a8491152c387d64b0a999c3032663018c13a532f8c92191c764532d82c23a72995c043030d4ca67c98ebf1ec54c9e32486c2a64b092c88e4f199e321dda991d21505b9428e85190be9a8745546a18ae4a64321cc3a8531f9df615ba98ec3ff09454c6e38f8f8ea633140c1fa84a29ccb01947324edd8b823b72913c5c1244d4c5e02c8024a15f15dc857531586de29c2042c085062d4c4e1e98f4d03e939ee0c98a44940b04740fa4a039cf63faa4ffca0513fe0fb450153118efa1e7a909c1e724254c3e33c8af8a09b4134251530d8b8e1c7c758530b878a4b6a984c72f07fa14fa388c72d0e214c1e3188248a60b058486553038b962e0a898c3c521e93e560668f949d771c7c18683ab1c123eb2237c0c108dd0fee88b80ee809f0fec6f891172262013a473cebb03f91fde35c85cf01a613ac0fa87f70ff621dc47288e6a09f1344827482f82ea20bc18b53018afa4bca787c5c71e1d4bfe1fa85891cae023422a4f1b8ea63c6c3b952fd8b8e3ac2402c37110094bee18680f923f13d7e7238f5ea25f008489752f987fa47ba97bc46905a61ac2831c7350b6a169483183fd0c8e128297ac75b1dfd4bce2e085eea5e3214c43987528f731bf43dc84baa5df215c4474f3b8ee60f5c37987528b2f1c841b383d110a621cc8078f3b0b2e39fa807c545201d12fe25f856ea5db0dc47b152eb87562da22fec5390bfa3b32748c5cb1d214ba678c81f4a0d703e4230906b03e90b8616382e0a5cf1734069830d03ea3d341eb52e5879a1e7a971c6770b0221cc3ac854d1dd94b861e687a4a5bf17a43d248dd8aee1c9446e501d81a6407487452dd9d8206ca96dc2c7223d23760eb88dca5b30d9c59852d186ce0dc45134dd78756375a94fc3ab164d17161f685c4a1bf0dec94f45c58aee1714293503b8ed20f14830903b07453c260cf929697572eac2a28f0897570eac5d54e07a5a216ea5d5cf090aa2381a5adcbab21be2d6a883c59101460dec1259045239a0d7c70691068ffb0c2433c836f0ff93d162c08f4497570cac86f872517554b3e23080f9259d4b5e3d687c8a5ab19c438987509ed713947b54f7785be0b743598f769e8b149c4458df71c06232c7a252d38cf21d4a703ce070ea94b463b48e0f07461abe357846ea58f1bfc96388baa2bf457c3b952cf89ae12da730c5871cc14b362c6841509f61152965c24b07014b2612b82de9caf0f9c72b52c79d421dca5acc72116b1408e4368ea120454b161b58b28a0671f1c3df475990e6219c3ac90330855490620a92409bc303dc3658de08fbb151c3ee52c3919621b423d410789fe041a960c71323dd4afe05092bd8c7e1a0a409c45d00aa204a95dc713200d4ae61d490f4a1d70afc16e4fcd8df23f3445e854d21d54ade230887b10c6151c75b46278c2a189c39952b5808a493a833c60d20cd4ace1b88e7ca56334646bc833319e121164228eb0a55f184c3128732a55b39bc13a52778c1a49da8f2c6250c420fa48f252ab8c26186c34152a9a1b21a0a5acc71f16b140c62bb903097b319e45ec5043809a410a953c60f0c2e1a12952c34d00920982951c07917b14a86227868aa53f092c1af5153a2a60d5a94ed03501260af294dc7050e6618343a452998b0e39847dd91d4a52f10647264593846e08ec16e4483857a423c946447f88fe164c241529596ce0ec45ca5293820a09bc180529184960b72947c30b1aa14a3615e82b50cc63762945ca4106e62bd2944c31107214a1e12582e69f5f11047d7528582ae0e82787c5771e1d4a0e31f92771c954a0632486a30d8149fe3258260a4fb1b84830527b8d4a1b0293cc63f0d0649de30b86c0a4eb1c1c3b7527384de0ae2938c60f0c3e1cca937d25b225149b6383876f0c1e418a935c9ef0762277a934c0590149499e33b8a48a4cb183c30f8730a4c7011c71a5261a4b649322abc5570b75497e3849232a4bb191c324853ea4b7184430f86c0a4b30dcc57b50718bbe41c292bc41908b548de3909236a4ab134c89e5253859a0e8a928c6b305c5493e3278260a49b191c398524b8e260c441ac52499dae3d6a923c41b0999491607b8de29e6b1d0479a5243858e0bfa920c46d099648fe0898024a06b)) (q (ReplayFast.packedGroup 6 0x1ba899c04d226551067e3856ea87f05ac294543da1723e0a91bc053032a06c283ec71f0b793b8e77187769fd3173c0b4923683670dc480781b29ea305a41b28f5103de1fd43f98ed710a206bc09683d69ea304ac09483d71ea206ba3e9c0d31fd21f4c83e543b83ae43a2a1cc01501dd50de2e4816b03e110b62168161035e06c43a781aa8f031fc43f98ea7113a1e042a185eea86b02640e95433873a0e8c0f3916ea8631acc78c538587ae04cc1b09384815f03dc08e80af041950be3b085130e3e167c47192fca85b1b84a00506b83ae034c26b906aa6333fa43f852ff84ae44726e6c6b30d61039e07385b70b4e140c73993191b9a05543c380e125fe3caaa15c56908a9039e2db85a70a060fdc07384a2a853124c89d536d8c8a4db29fac3471d8933960f28769078e0e8a66fc65b0d324fd2454ce2f103a385c30188a898ab315466f4cdb99ca33742138c5698ab31542138cda989700b462554278c7e1b02a12c3c9022a1e642da85b9099a15ac106542386e63542a10c2dd1625507e4068ec8a83b0af415d825104de402245ac6791169506e2858ecb0a19506605e80eea82f08f411d83a6a82b067c6f4446f88de16eaa09c78f0609434686889e8a82308e411d83009dcf066c77350d18e3e4342a07c4f10cee35b2951c67906e64a8a21bc4370d153756a078dd51b5a1b946d7540f9b6236dc3788dba9d471c7c7d68ea31e1d3e667cc8cf09af335e4198833b1a2d35e668c83351af13e667cc8d8ea81b024404d940b804a391c9294f698b923da2a04c4e3227d501e15491aaa80b073c0df856e8e9b160426e88671dae3dbc3a68ef689771b4425d9018a74b02649d2520f811e09bc90783050cce38429d2c17d04a24e92875c0cd21d544f62408ee30ef137b66f6913ca80705a48524eef8afa3bba1eac36f07a93f867f0862aa80313dc9c84feb8a3e15ba422c76110893aa62be8ea91fd5425684a87989d731ecc4124785875e1e1475c52998ba237c494c525d81c603ac0124ee19dc20832843c3e1210d471e92e853f1d9a12742c4902ea327147428f85af0b62471a258c695232504062588100a4c7190c93153ff9c9209d4033856ea7e30edc87a4d8188924fc219fc33f19ce349419b8d16867f0cfc676833519f50cfe19f83331b014ff6382870d06b94fee0e8845101594fe60a78174a7ef1c0418b51bb805a46ec0414101816e09ac08087d110494fd6136800505894fce89d913908a94fc632186889def160c77b53738b22395c012809108a93fa643d8e1503ae4dca6e6c09f0b2217541fa8e730a064d3422a81791cae03847f44173829e05ca1a5c34b1b994fbe0aa81eaa7db47ac4c553eb8da24f3a8ddd1bb048943362be90cca7d3170c8bf87f3113a17c286bc5cb21ad4f9e45982610c8a116299bc57d266d4f962be8fd8a1af118426986b921ae17c212ed27f05c609729f1cdef1f253a062be86770bd63a043a853e1807e4f7e322826091df148428d818a897723bc25d4fcf8b96034c7e790bea7bb014c013811b01052176317845d07de217440a53db839602929ecc4e127754f5e7958e609c0f0f1c0f287690bca381a9eac5450a9e10c20d5c5830a9e06ac218453b8b1614ea027c589009d4f4e10f8df29c3b0a0470e53d19b0234941968d8ea79f21ec7538200a79b173c3f98ea11f264d1475853cb8fe223649e4cf931f5a4d160b09344a24b162c2ea91251d9d4f1e6e98ded1f59493e1a7924ea78b02c406c53719a1e346c1428d069cdf39bc83a4e6390f638549b844f589ea398a9ccc5bf09d217c2805c5db0b7e414a3c3c155030912f628d9398840312ec25c854d201507fe10081ff0a9e15442cd859d097a23bc3c34f47861a3d1c85e484d8326213284dd09b06b14f0e2e185eea78305849dfc1ad08594ef60b588cca6fb077c1d581fea27f21ec70a937c8a83200c89f88810a8212ea9ddc5c10be148361ee837e95bb024c9064ad795ba2b5a940c4892501416e2c0905aa33708e48cd469b8d2a1a6a789c5811e253f9e2ba8fe6a023161480851a182ae468282bc58120ad3a2e2bc8e8a8fd713543f55327a64e128a9dcc4690d6148f62e0923d25e547860ef8ea71c2a1d8c8f0436386c635429dbc3af17214ed637091dea07303e427093b30be20ea444d87991c2a21ec36590389f7313847dc516589de45929d9c4e10be23ee444d51df878a418246dc8db10a11e1670a8ea70f061e142ce91de9d5f3abc2f84ed99db206c29d8c6470e714ebe1f483e50951333e3ae8776992f325c0938ccea75b148428f8324a7271b849c953ab85a2032a914c3772451489e2bf9226a75301b40a54fb990f6385407c820103fe153c7dc53a78afe4bca962d2c514714cfe27e933e8d8b192c12586c4a70f0dec9c3535da51a19dc9ae53a59c1a0af29d1c5c11e2d4e8623580caa13b147484e539f86de4b4a84dd09b06a917ce27985f2826b033409a539d8cee1be29cdc4a9094a119c28641fda01e07f29ccc51f0e6d4e5e07c84e111d148b611e922ca72b02446fd5393821613e49c8c46709914e3e0c981b2a71b0eac2cb523ba4762e3c3928b34a717148428f8328a71309bc9075387814637ea9c2c06d03a53c862f18f20a6f7138407c903f90f638542ce8599207d4d5e1ff8538a60b02b434588989db715f433b935709da) (ReplayFast.packedGroup 6 0x17b48208eb692970a6c14a8c5a928315ec827887b24a924ee8648b1e926f06a44b849298cf63dba485c3c50ed217941f4851d25b616ea448c3e507d214142e984a28c173acc44e45418b86075c27080f90a8244fca2741a98352519a123c5c31e8506a644881a90b862604123857d09be17b444e8ea10fe6186c309860b12521d849d18fad0e3e1ddc4ac896712421acc85f80cd250e1a14485867906e60f746c449298b8607744928f431361182e4c081a9048e22442e1857d09be17b444e8ea10c1624a4840894b123d24a630986210c161b042e1857d09be17b444f8873113a1fcc0ee83e5124a3c944b481f303ea05840668b1f12524a1c2c4894f257614f2487c373228d182e2e1857d09be17b444e87f303ba182c492890f03e524a62be84df0bda227c43392ab134a19dc3f48f8126fe253a487c5d50b8615f426f85ed113e219c4ab89a50cee3e040d68eda8c1717542e1857d0bda227475081dd0ec2182c7c18777121e23dc35980e9275d22460d489371121242e4a7931b12992246123821b0352170c4c0857d09be17b444e8ea10fe6077444891e7121643a44d5931b1351242e4839081120922462f485d70b16170c0ee81f302c225023f5c59107ca0f9c2298455014647ca305c53712ca22720d4c98b048e0e140098023003e00640d487eb0c161e6c2e885e10a3a008c00f91e5043207aa3f5c99303520f944c491d523de17760b08713126506a6123898120021fac3b0871f0352242c7d688d91d4e40343cd892683531fac38f87610aee091c4c089f30bba1e6c49d86d1112206a47d58219125117762ee879b12751fae0098523004640040c38247130224e4492816b136a47ac95589a50cee136c3f58d010a0a26aa4dac981120e138c3cd89810c42186c37189b50da217e46815001843e091a4cfc0e90d8525962e783e507d21fcc75081f5203e1dda4abc16102d639cc4d8494b8b8622743f98f251d420f944d589650ec23e3c98d90bf1f261c4c3bb89a9019a058429e86b30b12267c3f4894b250e255a7c1c5c30afa17b444e8ea10fe60f941f487611f9e42fc48f8777019a17548234937932651bc98d89888fa724dc4f489a100f61f4a78ec71f1349307e15792a4928716943cc494187ca14f43898f8f1325091e12389790026008c00f80191282250c043857d0026008c00f801903ba22ac2e1889b113a38543f981f302c2307c78e8f83123625848f1820f270e481c0c78e9e983f170c0ee88ab113a1fcc0f981611d422624739897f2102264a4a1c24727da250612389791302250447f898b28ce004c310801f0c260c342718bc112fe250c4c94bc18a02357a4a1c5cf03ba11c406986b928ae03bc3608bc09283091c4a094670b8622ac44e87f31d860584750898903ba0f942c48e730a7a1c4c7d6890721d226aa4a0d31b132524ce2e78f930ff62394758474d8cee25ea123c7a5255625e44c083e50026008ca3a874d0a4647548f7818506a60d4419582471266242c1b88d88848f091c1b892b32432138c26d8903042e2502123c1dd07ca476c4928d211b12369c60f85cf007218f41b79457048e0fca3a6d2ab0c4a184c39892fd0e9a24748ed8921124a136ca39474d8e9a19dc4d2945513411d361b8874d13623e0c77987f48e9b4acc1b894551342250c10b89e9200201ec77a85510e9a214a97ec933121624e449b83710e3e467497e54758c4a184ca2f873128e9515e3b085db08c2515aa3ac97b09b619dc4c9898928e71c7ca38c5f91b8d51be2ea91e6a8db033485f4f878eea3a847c353d1924a01ec4d25255913649526bccd7927a151ae3b085cf217e3e4c3bb802f0166388e06c8e2317cd51a60098023003e00649034f4b86da3d2aa33c0130046007c00c8086a8cb1c4c0d954638b1614e284ec5e703ca427283ec57d02c241f2a30c57d20f9517e2e891e6a053162c81453e185624f827c6c5751f1950ee3f9943a8b5716c42d5856e9f0315ec7c0545d8f56212a79cc58506d63ce29bcc6470c55451e2e191470aa2233a82ec53702d241724fec64f13f91a5634a91708fb7124c077440f881a103c3ed50058aea19dc9bc4fc59f8a1c7c8024fc3a5e6150c7e1512d8462196c3db510fa21e0982684cc5f05063422800c37111a53bde20684db0da244b480048d380f619dc2788eed11a2234c7018e671ded09ee13d8d54a8b716dc2505459857e0e427a8cf512431407e359901ea42f485c9cc4def81a64e646f781eea053060429e41ff89c607fa3e9c4d70fa507fe1d781fe8fbb1d743a084d508c2406436887dd2051515e87190808fbb1f744754a03875a280a0ffc6d1040203e40ff545586e23a32a29c16b0bb93a5e2e485831d2e50fa98cc1d71e474c6479150278f0e00349f74ebf80f6409a737c1690b9a07cc75f938e9c6738cc73752179bde43a275cceb905890d2e384834aa02f00f480b41a58032008c0d29216a8a334ec1488d30a89f07ec44d85450bd9513610c8ab4a77b17249de4f3983ae064c79c4e1780ae385c07f87d110353ebe2498faea897190c8175449870a0ca2a23c58b1d91395601b8e54a88b016c0e080a4a7ab107c0534ef7a7aa3bdaa21c11103c53a360b58e8ca753203429e488183023982401c0cd2751080640388f31006220407c86d104011b6e31e83f100eb1b6c122406f80ea)))) (q (q (q (ReplayFast.packedGroup 6 0x50920baca4103ba170c4c18987041e2b441d588c507a222ac44d889d1c2a1fcc74f937d1d8607d40cb8199016200bc3d787e306ce05d221ac9e9086a08545b9443593d2170421a8ea9172113e6840946a886b2c6c54683c9041e290429b889d1d4210d45b985c30fe607740fa80cd114e215c0848ddd0212420427c8b830a3211ac1648df4886b10d410a89e8886b2a345c7876103ba170c1e48985131210d427993bb1136227458d88410fe63a840fa8fad0eee033438986b3247647f417182e71da60b2c12b8efb244910d65468b8f0ec207742e185e5130a26242d285b10b6a16e43b38211095a29045c4857f0a6e500c270889d16623f3c3f98ea116362e0c0fa8777019a1acc17182e70952129c164825504ae4d5421f84351f8e4c7a256c3c90dc20454a128789212902be2f48119079a08b427085c30be2229c42b81dd113a1fcc0fa861b023a0f5c1b080f915a20f2406690e917063b0c0b088a1117e2c6c25685e9023226144c4819d015e169c2db85b90c421acc35f86bd26d21bea310c4a9094e14342218dfa8c37170c0ee84e10be222743f981f5019a43a45c18ec302c2226c70a811926fa2b443108a41033a186a1c6c1dd0ec60eb476181f5071a0e3c1e8802f029e033c19782c5237e05d2310c5370b8622743f98ec3114e1f6426f86211e8e0c3478f462193d2042427c8cd48c3713842f888a70fb2215c44f88670bd212b418693850ae216445bd850d0cee47dc2068f97085517b6370819d07920454a12820d0a8315a47e044f9899e170c8ec84cf0be2226c70a8ebd15a22cc41078a41151a085c5c684cf1d2622743f985c31d86058c195889f10ce3a8444d88410afe2e3c3b087771f5a18cc3b081dd099e04644c1898721021ad45c1946b0a0613e41c88b7b17121c049fb840d106e20e443087b71c7a19cc2154519930a26240a5821522262dcc7a58af48a1302c407e8e7489bb3ca459843df8b9203440b781f08367092c1bd82b480e706cc03992de8367264c039897928ce0f7c0d98c5b12363a344c441b38bda519c2e7807307be12ec0eb83e523aa47bc0b0871303e61fd44398ed70366246a25dc1f9044d0f7e4c589810bda519c03981f90c4a007c309801928be1cc410e811707be26744cd89010e3e03e42fc84e319c50f7e10e88ff1326173c835897f13261894309945f0e62138c1868bc1255626244bd871f121501ce039821b28ce12ec4c585c30bda24dc0fc8981003e006408b88ff0a824ecc1d483de89a31b2c6f143df8d960c0c163895480e712eca33807312b2436c48d89890b7a262a0d4c5c320b901de1258e0c80e712ec2f681f9044a1374310861b0c2601cc34191f323d2140c0a386c1250e2552039c93709a20eec2f285ed03f20f941f3861b003201cc2c4896508b2028413a9413034901ce4c085ed28ce12ec3a684d10efa0f340d485091316137c455889f10ce226c2be81d70fba21ec70a85db07be25ec4c9891b11ea103421881931dba154c474807700e60ed428c80fb28b91f76455889f1dae226c70a85c30afa0f7c2a8874b27ca41dc1da891b11ea373c7b180fd01f6212c01487d382c61eaa284c4d109ba1f4c4c084bb0e9a18841f283e90c2635d41ee8d991316137c6e38509028e05242ea8c8d09520a643618f7112911f4e4c0893728ce12ec3a6898b0e260eec2be84df1156227c4508873117e1d4439e90610d961be435991d712a9137649b84d107761da425d83e50026008c30992af030a253c29f855b0b12169c2ea90e1255614244d190c912b637246e283dd0e9e355a268c79d09770884312861309a20f9439891d502c2517c38985ed03f22604310801f0c36006408b879b0dc612ec47f80f909c6338436889988977188430d86e328ce17b400c81f9003e045c0eb89810026133c3e98501014e12ec48189090b0219dc43f8741264112ee07c84bb04021b449e88c568977269c493858109b9080607c84bb0402153c83d47d3899e519c2f681d713021f4c0c987dd20f64c6440389ab133e26b447990028fbb176c48389051212173c3ee47d383ae23dc791891e89a31e6c2f684d103f216342f086250c361d2410f81a489a317b4a338981043e0f948f784d1123a25344d08fa30442240a268c3e523de13443e988a50cee136c49289a91242064c2a18ebf13d1150e31086130a85249638f892502d613741108906921719dca3847d3a55619dc48544d187ca47bc45287d31312134400983e523de008c0c383ed1bd633fc069822102d623da3e9c4710fa61c7c11089388fa7248411087d2934b1c7c3a9499f8da226b226ec4dd1fe1242e26d94708bdb06a44b885ed121524e64928907127226c44d589a527a2135c20683ed1d2d17b6a34899f0bd926d68ea835123dd17b64da8d011236264c4cc83710b0a0f940098023003e006404394550bda4b044c44d018ed217d484e4c5b86e2246a4dac21912f1242e485898a933f51a44858213131521fe43f88ed1ded242ea34890b126d1dfe3a08edf0efd242e0f285e9121625524b4cec906a614e2485c90b0f39259e1a383490a7d25961f283e708a604fc22c495993121c7c4c94957a1ea4b6c1a58538929f0f940098023030a4abc29e45bd82d616f24a6cf1d1341224638f87728bdb1d047a088a28a8747b44cf889089a7134c2df85430a9a) (ReplayFast.packedGroup 6 0x7b45ea87ad0f620c5c304860522e2389470e41ed800e2f2c01784ab06c20c441ad8313070e2f7c059832b0a360bdc5f59191104220943e087e10f9607b45d88127053206b400080d927f2107c23883ed08022f820f6c02f0166464441287cb04721c4c1c38bdf175a0e241c582bf019a16cc2d7851d0a22146c290805d05ea032c5e18025023a393c02080d903da2f84238847908e611dc2cf8be311c605243bc89e913fe1dec04d89ba800f0c4c1c3826912ba12ac134832b17e60a0431c86990f5a1ec49fb8007029e099c5e98815106a1a523d6c8191046387430191708d3318e4140823706260e1c1c482bf019a16cc2d7851d0a3614842af8c27182e0b8c53c8ae516361dec12882fb143e032c47b80248c7308dc195851f0a3a192c613869f0c56195470e8815106220d48b8860912b20c5a134c4ab0166464441087ad0c722fcc14082688c7302cc8c888250d960c4c1c3869904ae09543e786630c711f3e11b80b3057e08cc06685b30b5e147c28e851b0a4218ac8c986bd26c22f4460b8c19005e053c1f087b300a2267c01246998d322b9414d8299184246f45dc4699854a18e63768c20895702cc3e78bdd12f61a648c88821104a303c3e580b3057e08cc066851b069e0a845e88c29005e053c2558c192086203423882e301b212440958c1c89571c041f086390f661b2432a84aa92f70c4c1c3895d982e0bdc61347cf97ba0c4c1c3838b070a303c5e88c17029e0f645f9802f01660afc3e786cb232220843d69341177200fc15681cb12f60c023e7cc17046e0afc066851f0a3a309c3c1825705c61a7c49b862b18421954142879301660f2c17d81f91792047470b4783984e305c059823316261e4c1e582fb03f22f2408e805707a203fc42787cf1d4e1eac3c1895c92b3053c5e8431381660cac5e883130f62208c160493980620a3412049098a3e146c7054827980217b64cc83eb019a19142d7851b0b42242425485ed104e2eec23c898b04be2c940248525175d209e06682e3019a16841f585af0952146c12f8ae500920a645e78939182517b64848bff133200cc0598bb9024e17b460984791c4517b64cc824b1772146c2b185550bda058429281ad03a628922f6cbff0c8a0a945dc82770c720f8411b851f0a3a209c32e862b0d1e2fcc02a91710bda2082484cbff133218e41f080b3046e146c2b18555126e256413b82a50496266c41381610a4a074c51281ad12122ef432d91992321209e152827717fe02cc61386992322209c4ce8baf17660d1c896870117692676059839717e5266e5db8c15072e2fc24accc0f133208dc49b8bff13362ee409380330166309c8c8839710422fcc3e086630956256420f808293370a645dc499997fe08dc1588999126e266c4ce8477254230724cec0b31c7a216c40e9191184d266e4cc863907c2266c23b82b117fe02cc119899d0d3246444108bd1183a0d1c2278c0912b21c0432a86c8933f0bd4065499d846e24dc613499b93320ac40198bff016608dc49b863907c219141198bd1184e0d1c34c8c09058a1c0441088ad0d920fbc32a8687883e1a1a4ccd1bd131703341714981807e0ab49ed497f85ee464a4bdc13d24d1259615793de92b7146c290935e815b107c05649598c7e1a1a49bc65d126d253632184549273149423c8b24805b109c01649378a3e147431f9088924f17e43d1492580a6048404148ef808623ba490c51b0a4200f448e491f8076147429080bb262d24760e1818692172f440d68bb892132ecc0d68bcc8aaf15542ab42e584ae0b92483c5af098924164398ed71ef50cf67cc833d19ce0cec67d49038bf2143a480c41f20f10e5e34c91951c4a0b121cac397072921760ab81868f6f0794842402d805a2172274c4e91f9d1d8e2e387b6807300e43b1469d804e1a722dec5730b7923de04793888db700e436d48f58af250fa31ec58725310fce31e83f291e30b5c71f48e980da312a470c13b2851231615993fa8d5f18e472a40c981921aba3acc5810eb122962c08fe480130f8400448058b0a201243bc57720e520e62ed92b68fc7002c94e47dd8b7e425a3dbc5771e651ebe0f48e0e87e700e41f94789856e072c15c47819d8605849c245998b9a1e042cd85991e3243a23c0c5cd01a6120480e88770b3a23843bb47638c7a440c122474d8b1e1e9234bc0470812127488c90788c4317549ab461b8c361884478829b053231b2310c61b18d234c414e8d3a8c37186c3108283050a31ea310c61b18de0a2c6aa461b85020a241438c7684f7186c13d937105020a24689461b8c36514414682951a69186e6838d050536343213dc27904fe09ea2fdc4a70a1a0fdc25445ed8f5a099a2bdc057230e0902270cc9d0bf6462221ac41f08390e363088f9c82eb2a345208b31241a06240b48cf0815f170c0ee843502ea27a40578ad10756231445583d31136227470a87f3140a4df2057c43502ea27a40ee85c3015e2e443b183ad0f0215ec5c484e10be2226c45388411d4e215c1c7838d0d321e0a2bdc5c3015e2e443b183ad0f0204541d68763086a05d44f481dd0b8617648748b831bca2dec2bd84ef22ca37e444d88a70a922104753885710c60e3434b8782815f10d40ba89e9148202bc2f68b88886b14dc44d8e151d7a2b4430d8435171d186e29b88a710ae0dc477a45198dc2)) (q (ReplayFast.packedGroup 6 0x144451b85cf0a3a1c4c2f6905d16cd17b63b287330c8e19043c5859f8bf2375228ec769079a0dd42888a3706ca0dfc3908d8e8a231da43ad82130a3912ae1b3876907562a0c0eb83750eca16942558a370a222d7c7c68b650b1617f40eb85cf0eb6058474c457b8b9e1d6c2d287f31d4207cc7bf87748a231da41d5875b0a2214767948b668a2316440eb85cf07561da43ad85a5043a481477a88510fe63a847b481f30eea3dfc5b244ab8ed20eac79c8a8286eb0dd42558ad50ed24baa255ca9106ea2b540eb84ab148a3aac5c988dd171e163c1b387650b4a17f40e28472895705a440244738f1a360a1c9d3270d8d0e2642883d286eb0f2454883cd07120e4c1bf8a450b720dd45c9821713da0d947a84375879a17a41ba8ee08727084c1078b9313da170c1b38f4687131da45b44375831e067452283651e6d09b61e1904a8487082c0a08228846308c437486f5187108c661f86ef186d001e1c4800717fe09b411883930a3e146c926835c8463001c5ff82310712090c2b085b10f3212ac1ba860d0a3e1484239835d065209c41638ae4895712ac121855f0ac219bc1bac26d000e2ffc352823b0a3a147c315864706ea48a43cf4375800e2ffc066823107120dd457244ab8486001c5ff8389095609b21c9c51f0a420e4a255c63f0b62147c290856108e60d7c1ae84ab0f320e4e1c9832889570f743cf44738a3e146c398440185d60ada1eccbd318821494619438b86e2287a1c4c3d904db090c611825f8dd2309a118c00717fe09dc12f8283046209b416b840084db09b412f423184be09e4121838b04be0a141408231048603345e88c0f1846309c6108343069e1a4432d8389181230a460c87010c6614941f0889310c2221a200c9af17710f6600388f117fd097e12f8bf287172fac3748be884bf097c1c5866317ba0a44610438b84be09dc13a805d07162f721bac51f0a420b1c1ba915a87170a3c5dc43758476147c28e82cb26f20b9a12fc27704be2fb45dc838b000e2ffc12f837517a20a6414e802f019a308c6148c0f18420d0c175838918122f2460c8235029e02c402983e10a4a1e9c42d888687170d3c5dc8299181d0e262d7851b0b42410c70f8441094d0dd611d851f0a3a1a94325862a84bf198c12f829d1841097e5dc860d04ee001c5ff823b0a3a148401f805d236e097a121c00717fe0bcc1214269850a3ea2124c057046238bc3d386072311090e0038bff0492090c1c4826904db09e45ee426986562f742bd8bc88487090c1a78343000e2ffc11d86ab04d20cac17982ed04d90b0614292d71f5109b66048c2917a230845e4826d17e5090e1218c0e84db053c1428fa91c364fda134c51f0a3a1974322862a84930bb45f94243800e2ffc1768243000e2ffc355823b0a3e1474124862b04a6095c322826715c909265f982490cba099c32a8243000e2ffc355826905e62b945e8802f17920364058811d2312205436287c71cb909a600382c717fd09260038bff05e2001c5ff82f30cba19543068243047616cc28f851d0ac60834124824b1d6a474460b424986c2147c290832906b21c4c133800717fe0cac572825517e62b9411d851d0a4209241648e4284cf0a0414d8bf68493158c2d9820d0a3609b440c8e2f107e20a460b83cf061e29c457a83751f462ac2121c361000e2ffc11d80cd04860d7c17382670caa19a4195824912722f72124c8091c5e38745f9424386c2001c5ff86ab04760d7c17680350a3e14748494035856e09ec5724007819a00d41b08243057e0cac003835f05ba2f7449c8809103a1a54611869f0c8e1b0a003c007069200d41b08269057e30a41248c19104e1d3c61042498a36410c70f84910882036661186f3184100d60038035181e0d0c5ee4035800e090c1c58bd1006208fc11e80b3057e03341958c0f068a0b0449b8b1f07b203643e48637006a092431d8c4087b30c341ee942081b3036435c8c2285830d1401880b30656147c29082c1260e092431d8c3c871708fc8754389806200bc5e5426984d20c4e60e86f5184509a660e8007047a090c49b86f71841001e0038c088487001c604826906260d241a180b3057e146c5f98c271852303c1408243072e30845dc85ed22ce3062134cbdd06260cac003838904d20cac059851f0a4245ec160c2c110110e260598c0d17de2f6c8c8827923850b0640e944905810c4e5e8800701660cac0178c0906260d0c1a28c2717ba30a48c8863b18090c4e0038c0906560c4c1c480b3184e303c5ee91911cb624e21c4c34918510c4e11c82bf0a3e147428d824305ee308433182a50c8a17b48c9862b1832410c35e880c85ef1c4c1af42438e9e303a0f6c20b05ed001e5e88007006202cc119832b029e07b48c88821104a18dc120824904ee0a4413c86010f6601445f991ab184107b60f68007062625ec1218c2685ef04f41114243870e0e2c1c2824305ee304417d8bc685ef00c40a7823f057e03345f982dd182e0f643c14243848609a613c8bf284870cac1218bf283db001c018823f06260e1c18880b30656147c28d836112720d6c404880f1c5e20743e5919103da2f9c13482f7249a30fa134c239186230bc33482678a3e147484541ed816646445f382c50c0638745fe8bf517f6191c0f6811d05f62f120f6c0b301b211c48b54007865612ac0038bcb029e) (ReplayFast.packedGroup 6 0x14943b846058b9e4b721d3c769074d11f606987f910f211f487446038b9e13ac06986b9070e43a2240c6350902217c35d45fb8b863df46e945b9831221741ab459786f650d22bdc73d0a9a3f2a288c1df07564d1a285c5cf1f7d12a61e387b6890318d401983ee880318c414b8c9c85170a2c0138812870f166c2ce8ee309010cc60ee87f686471cbc766425989fe3f7a0bac5b90eb6165c302857b0c2a05d42568f2903461d6c2cb86030af6185439541758c2a15ec30186330c0a165c3ad81750e56500c0d1cf3915a505d6039878b02ea165c3ad86050c66173c359877711c61fe47638765225218542bd83870c720efc30181dd0ece1da42d2832303460f746bc864b11e244cc31582ff04e249fa0d1c18920da436c45792f314c105d63b4876506461e2c31c82150c2a15ec1c383bf0c0618142cb863303ba05d42da85a507ba068c12c87131f5a238c3fc88af143d09666bc8f671be6506c76484a10b1227ec6c38db3066235f20d1c32300e616d42d282590aba068c1048303060a0b247e38401049a22cc16a91ab0952142c6ea44019af20b9c88b873484b30c8c2dc820d04b214441278d7905be1904200451180e607742e787331af20934825865502bd096619180730b6a169412c87330ef235e41308045009244cc2fd906d13d21ae4288830b160d09662dc81dd0b9e096432ac1610d2909660af904b04b2457495846158f3618e22bdc603144e165c30286330c72180c2bd861502d62cc230ac6150f3642943c646159d4628c22bdc6c50c0618142cb863303ba18542be86db145a19545158ecb0b12418c2bd8503136d195630185970c6618142be86db145a244c48885d903ba173c2dc85b50eb616942f5867709da226c44e889f0fe63a844338eb10eee1c7438a86b30d6a51b425483eb0856153c2a3840d10c628bc20784ad01724f9450846158c0a165c31985cf0a6e227475081dd0fe63e4c0b08eb1113e3b5c43386550b1216943c08b2a870f257c30189170b2e18cc31c860326ce18141df823b0c2a08f43b281690e661c841c3478d946627cc5ab478382c227643c0c4ed277e3b6a3bdc4ed27823b6a3bcd1f11afd1d3e0ee85cf25d23eb23a6c94d0d151cc611c823b05fd1cae7948a42870f33f4674838719dd1c0600590148cd346747d646038b2e181431986390e02180c2d2879b0eca1cac33484aa8e572e340b88ea28c07165c30187008af713cc2bd47018b2e181431986c503ba173c3b2875b0b4a3bfc980889d0fe607cc0b084ab24751b6e2738ded21011b1636286388cd3173c0b086691f2515ee2e785f10af62272362c79b16651a6635b87270ef119562bd90fc8c7700347fc46398c0a165c31981750c722ca42e787650b4a3c5c8fd88e30ff23e4c0b084ab16e518e630285970c6607742e781750eb618ec32a86390d2b07cc334c7fb11ca3c5a32ac63b0c0a165c31981750eca16942e78f1723f6238c3fc8f251f26294c0b084dc8c7705d4594463982d23ca452a433f867e35e2319c1750c661da45ae46338c661da459346338b2e18142e787650ed21d6c2d286030c6608443cd8adb0e42075c3ba88e30ff222347a78b9b1e0e12aa319c6030b9e1da43ad87210eea238c46f8e6710e618cc0b490108c671e6c5274609a1ca2a3a19fc1c5067d18163028a8f0f3605d4542460594fa165c301c72125e918062ae912082db0dac0b6872519e5165e54886010c0608442cb46038c06181456a46078c86190476446058c022cd485c87650b4a075c74e8f6902c212ac5c746038b2e1e6c5c9460182ea2ddc522879b166a2e4c3b485fd8b8643f43f98f2516d1165e0ba8b7688e7170c8a2437589e627b20e7d37716a905d60ba8b35039e11cc3c68213041e05d41e683750e9a27545998a7d0b82135c44e88a70fb2215c3f9819d0b72083407b84f3061a1e0226bc5c121790dd62dc81cf095a01cc239819d0f1a084c10785a502ea1da43b2875b12c629fc5a189d7167e173c9ec889d1d421dd438f8b41095605fc0bc904a839f1da40ba83750f1a11cc0ba84d70b2e2adc3ad81d716663bfc455923b039e22722cbc17514f9135e0ba878b1b421d6c6cd8a7d0b9e1b9c3778e090eed11ce239876902ea0f342dc8b27166629f4513853703ba226c44e8e150fe63af41238ab716620f24770855d0af511ce3b48175079a4b441bf8473253e16e455b84ad042e2cbc90c84e313a90dd6728929f1571073e2c5857a82eb05d41ba87650eb616941b385970e420f444288ea11e2a171c2e784730c0207140e785fd09ad18061e6817506ce0dfc23945ed8e423c5447188df1cce21cc80845118e6a1c846b344dd8b0e17f226bca6b04263bfc55444ab8b1617f20bac3cd06ea1d941d485110b721d6c2d2817509ba148c26b837f25a2089c770855d034217f40c28721007a12aa26ec5ed0e4213740b8893289bb13745c644d786ea1d942d285230b1617f40e281c306ce1c84255cc791b1e03d439992330c82361468c8d89084e0a5c36d417586ea12ac3ad81750426087453289c70b9e0d9c390851c82eb0f341ba87650a2212ac2dc85a506fe4b440ba85870bfa05843908d8f1266299410b84ad137e2a2c90c84cf09ae418c5444175a5a20f341bf873502ea1cac6c745ed951e235c546451d91b63bd2288c76909562b1c3b483751506))) (q (q (ReplayFast.packedGroup 6 0x2bd40f288510fe6213c43d84ad1712138c4c1873d0aa215342bd8ed11ce2046c36581f50b3612d24c1c989130a0dc42c28755136e48ea037c92913d22d944c3898300dd24a63cf89b113b20f1410b85cf06e216144c3898315a2075c4dd8b830d722e244d184d508c224a457a8b7b0b1a141c05089ab0ce23f3436590610ad21cf422a92c3243527661e284ff0dc2439c2b49060925319dc4dd8b8309ca1ae44d8821715a23ce459881d71306261c1e283711346480457a86cb1636490c49485f9055236b24ddc9b1042e2b4479c8b3103ae26244c18985130e4e4c5c489a315ea26de43c8b1a93632d94959821715a126be08187a4935b040c5b949ab88b6115c2b4840b07d6477c3658de690ff13c443f8867131526a60818222934f07e411149a3832618140b381630bbe173c1b883090cf20f5c427885110a6385475088731fba401c90d80fb01fa1c7438a85490e8618cc7d8499d8cf23d6c2a8921a9317161403d8fc8876715348124103951a262c1d9821102062e0c2e6899d13d2034c9cc889d0fe64d243018ae293434e64a1d889c933f473c16f499d84360eca4c5c98b0765266e1259287133344d416f498b843e2e321d9c3b3151925ee70a8fdc92bb002ca1c43b3971e0ecc4f481030b322e0a1d9c22107662a32489c04310b90ece4ae891303ca0ecc3ce45998d7213ac2cc495d948225745c68913171e0edc5c88ad10a6e226c753857f03263f6407b8b1b09a3134480149638b6a16dc1d0495d971e244c0818b8d17060eec3be8537114222fc44d857f0b9a0e141e68ad11eca075c0c98fd909ce1ae41da80f7108e2c6c41482c706061b2c37086390df62e2433c830f26f620e24acc24b23964c8a494c2c71b0e362c0a38141118e46ca489c913171d21be43786fe92272d945c681031706436c36d47d38b6a16dc8644103951a040c3e9821915a2087c49447d38206086456881030f36433c4898103044227a410f8b1b14820b1c9f887d32546217457a83dd129b4c9412591ce8403138c100491392262d9249cc6eb1ac11d363a6845a92532e3c5208f391661244e489821f0205244e489879b020711c40818b8c92272e442388103171a08645208f3515a1244615f925091bb1acc943489386be0d5418885cf03ba1c4c4fe8fad11b2238c42087f9072243ac0fa410380e22a32057c5c3217901c60388103015d210e2d285b50945040e03881030b8623741bc891110862c6c455889d11262e3a488cec711552376455923b113a3a847d68b8e86b747f41ad4103820602bc038410380e2290429b889d113621042e1810307ba2e3c58d88939d421fcc3b08f930eea1ccc0ee8391057e224a3efc7df27f102be0578b72820711cc5984071951a01c45b240e181c211ac0f481032755236e04c82b490c30d9c1eb4071a5be01c44308b8291af133403948938fe63a840fa8777110f033492848618422216c4308ad090f31d7c99291310d7e1af484f486f8ce23dc2430c5c3131226145c883bb0ed2086c4f48b1b058e43241ce81e710c2480c3e990090f1e490c031830290c31da481c938320c1216e3be88498bd21e7241fc62b0d7e4b223e9c0eb26851e867ad855127011dfe26f93ce8da71af416582e28caf059c3e94071970620fc0388b650bd2195c3d088451635195e2f4822684db03847ba407196ca29045c7807103ca09b45c883b38ed2432458d426d80e226241d9826d16350ece038821513d207e41e68af50efa15fc979889f1dae21cc44d8ea71306261c8018eef219e3d6c9458f7b0d960ecc807875716f64dd442487150e3a195c5c486d310dd01c62bf92f3113e3b5c4398a8d079a17a45688f650efe0ed44248071044a216c58d4071832615fc7ec80f71306261c57a928b1ef6451c0da8b7b02ce058c0388de50f5203ec5c4477f95a2064c2bf8a8d1fb203dc979889b1d4e1d741db8b1b058e1dfa1dcc0e9118e460c87f426d87724cf40f293f1058e092c18c82dd01d6038c7e3826c90bf124c173485b858e03a49484845858e339241fca8d14822e3c7f48b308ceb1c4c3598673a3fa0d62037c3711dea214c76b887310a23a843f985cf0ec2147438a8ec3217e1ddc0b38163019e1ad4339871d243615443a1806f1ce119ce33a86731f6201bc0ca8e70905f053c417483585ce0b74997927a9063160c03f8928904f174c790407580ea0fca411c23b047a391240cc04527bd1e5e3cb88138e0a1d22402c5590ab619ba145c42705151f3e15287b78cc64cc23d9c3191c811ec60088021030e48b23d6cd5119d60cbc6a743ed89ca0fb423f415d82ba07aa344d0d90d111e360968121192d1e063068ff482b3005c0ac90748ecf0eec34288170e8e41823b2c6450d091d7e36e874723bd1cce0b0924a8e571d9438287988d8b006c8ab433b873a3f4c1d143279b063474362833b0672368c1938cf48d8b360c68e832d1af51aee0ee88448d2b067c9ca42938d2a0a4c14c8d128d2b35541478d1a8d27170484084e720a919565388af715d619549808f8f2636227457a87f31f264c0444f8ed710ce1c4c2be86db15e23b2c2ea8aef0a761dec50d46558d26195457b469395ce2be45758a711562173c78b88d91d4e3fb457d879b271a2bb232acae715f215f4390923d15d50e1e27586b9070d18e62738ef08c671d7c34987768c2b) (ReplayFast.packedGroup 6 0x27b40708167042e10bc4ec89e306e219dc4a787f5071619a49a28f928717085c4ef416782ce2914070837f96d24acc56a4167879a088c07085cf06fe059c51b81dd0ec24f2c9e68e151082214445d8a1327260eac8fa937d147e0f441c784af09660e2c15f80e90a122c6c51d45098cee494437c4167879a088c4ec81671cfa2b2a0b3c3710b9e11c433b894f10021fd44139393158e075c7ee81f303ea25bc4b58b6302ce058c28449d986e211c42918e7307ea3b2c0b08353136a2f146c280751a31253e43990cb268a1d4a413c8df0fea4f221bfc5cf0a0a146c1e68175129e285450b867706fe4b446c38d8909b641a44ec8e61204e209a50ace73163605845148a1501cf075c0734a179492285c9c68a2a93b328645178a4d07563cf24a7c3cd0a0a0dc40ff8ab913b20dfc6c384db2726253a55cc1ff1ce63b2c58d81610e262ae45aa938e93b32cec9598abc929f2cfc9598ac081c30f343cf83cd01c2088c5da8bbc885f26e44ea81ff13d9038610b85d10b0e0384217894f131e264c58f9131058e0f1418c831b15b60c0c4c2932f25fd253e3b485d10b0e0f144ec80731782079c57a8917147a28fc35c84d5129e287a57ac3c50ed227645e081e70b6e075403985cf0ba2161c1b8858515ea064c30281611cc20c8c389872d267a1d7c3b48eb516e618ac39e82d31b9a440257ac073042e17442c3893d159a2b3c35c84d5156a253e1638adb243a0c0c997916a8a8717442c384db25c510be5dd85050a861da42e885870ebe0f144ec8af50d06253c5d9898f148a2dfc2178af910f22c7a5d9c769078a2bd44ec8505176628fc3f28a3a9767173c0eb83c517760dc42c281930c0a058473087130e5a4cf45d8c75f0ed23ad45b9862b0e7a4bdc3599100929f2b3c56587e58cee136c6d640e19786075c07087e5170e29147378b348fcb0f341bf92d103ae1f945138a3d01ce05844ec8e61147e49bc5d847e583ae3ce40c98b2d0c0a058473089d924de2ec459741079c8e1882073c72106ce173c0f9850b0ff6214446588e51e7503865e185d10b0e44bc4a780e7148a2cd40b48bc5020e03845d98af903ce444a083c505271e1f943f38e150fe63f7407b8f5d03dd039e2c385d1225e253c3b48107079a4b441bf8bc7147e2ecc90c80e709b628ea5e3c1d71e72064c597860502c239cc90c84db16552f0e10b8bc315a92f161b8867926b23d2a5e1c217156e284c0ffc3710e4207fc0b4859d0a161814465900e9783174428d85e10b7603241d14b419f8e2d025dec1e50ba2146c2568e0697771cbc97c4bb5878607942e88769213a505c1e1821303ca17442c3851b0bc21da45d985bb086611ac7e3904b02f62ed25dbc2c72522127499243a7878a1d7c28d8179038606e4708826f1c66480c1d34bb586323ed25d9d12b0c412ec635c84d51b252bd67398ecb06964cf407383a08c431da41e283a088fb181c3414433830618821c4c0d309d6173477a885110aa1fcc23e843303dd09b61d593cd0711041e28285d10a36119c413810703ce09b498e8e468a97385457a854b1d3d2ebe76a8798975b0f9c1f488d68d77173c35d4b9b8bf236b25c8c4451c8e209a5c7c7131cbd26c616389b0971b05fc31043a79c8e009416683a697130e7487883a296f747fc5b9c98523bd2d962738eae96af13c47744b558a161f9a5a0c1e507862d025a1ced313092d06a0b904a8fef1dac7f0438781a60e1c3fb4b318b4e07549a54b258a364cbc71545fd8bfa2cd21fcc3f90a792c6e73985dd1d952c2611c823b05f91b0e71486c2960f01cc88a4af58bb6414a52aca5506ad2b8e0be825506a92b6e0829115242a09548624ad180920b9a554cf211c6529860cc81971f61199e33386a694ab3d5c1aa473b89ee1cea527c24b218929067e3904a946713c42718a3b216228fa518c115272128b60f283c3218d281611c82370569280e869852a93ff07941e18ee093fb1da416383c5074616dc98585f9094d26ee35f9182936f1da41e2875f22620b1c99e831b074607540fa80cd118e0b744c2824b13634ccc921459782fa165a4d7c45f094526ae3248456935301cc01249a387920c124cec3c90605262616f881905c5261e16f92b505c5261637080731d690d6e359835a906348144e34785983a30843788c228c07195458445ed82e23f522a2d46b07210f5626d883084b3117c370825883ff173c0b485ec80df01bc4d789ad130e07fc1098ad1043a27a457a836f07aa19e45c88b8f03ae12d477a8b83109e214c70a88730a8a1cf42a891df20f64e0a2a2ceed0eae2dec2a2937720f62e220ffc06f135e261c4d6899d043a27a4186898517224edc0ff8b8903ae1e141e991f90d96214407b8602930b08744f4830d03ae268c96c8361078a26244c28b1b058e21e4985824b18024e9416e87af01dd268e18683d710a2214c3f98ea110e6268c1868b8f0e6a48ec3b987530de241624d1c989130a43a44db8b82930f26bc4d6806f130e26761098ad0930f075c10e89e9061a2d941d58a0325f647e41e98b91171203dc42886e10c071fcca0086029307075c1d5931292530b1c4ac4603a1d22e0a2bdc1dd25cd01be0378a40896b3bd47a6860280df2e3c4d68103135e24a44f489a900de0dc477a88510fe6180c5c185cf0f3e0f1c3b483711dea214c76b8873133a)) (q (ReplayFast.packedGroup 6 0x3d4c1eb855103220654428885320621fcc6fb8ed71de61c8c0f784b3035e109c0044605a8aa291a2cfc0b900de0d9c78186790cee05c441e86310b3e18141958735034e1c941b38d8f19f60724642802b00021efc4058c9c8c0b0cac05c873500de1c940b8818919f5167e1b380b900de3bd49778f4e8af702e4037454b8bf232ca2a1cadd2885147686183a28a13011c3ed44b58cca1e5a200c02b08010d261a4925e8967172447a44af82062a72255c0471f5d120e502941c885b16042164469a67a5032217ca050905103e1f1840e87a70dec9d243a7a67a40221c5c4f111490e261bb923886ff159c77342e18d96041a136c5d10b0e0b9c16f80bf07f5096638484aa83ff03041fd4107a1ea0b1c18c8adb0605039e137830481c307a42358eea81730f343cf80e104260874a2f85d10b0e02e4073853b03021c4c397872d13da0c340838ad503ae263c9758b6917561ff447392fb23f20d8457c818f171603dc0e98eb5270e500431e41078302517c4c78107131e1da4186818123aa0fac2e8853b0e5a1cbc389945f0b0e2dfc33b84f120ae22f437e86ff0d961acc5b981671df64bdc31e41079ce60dfa073c21d0ba2161c4f6830d020e075c59a836710c20e244278853170e38540ff8b8b26ee1b8439d8b7f0816039a0ffc8730a8641ec5bf9137201d041e1098ad481cf17442c3867709e21d6205cc0e1042608740d385d10b0e148c2e780e7020e4f2c9e688cb10ca07fc195853b03021c4c05c830d070e09b45668b1b159619dc278905a817324cc3a7802f1c2a173c4e388f911fa20c474f91f526fa1aec0cb819901721f7a0ffd3cd10a207fc186826d10c22ada0ffc9d51bae271a083c0e70b9e038410e85d1020e14ec0c091d507d6277c1c381ff1ce62d820ffc30d0e26173c5af867709e2415c42988bd11be0f4c37e877507521b2c3ad87990bf21d1c6ec8d6c820f039c2e780e1043a277c083838716c1041e070821d01ce277c0ba945f0ba2161c2f0851b171a041c73983f51d9614040bc862726e611ac06084a2820f03842e885870bc2146c5af867709e22e6c30390690d0639840dc90d881cf173c070945f01ce0e1c08381ff04b225f41bf41ff830239cc2c38b8d0ba214ec396872f0e26146c1e281ff06c20dbc99e875f0ed2261431592f707161af457241ff861a173c1eb851d10a2214c2ce87f31d4221cc0fa87730ea60334359867713fa2c52083c5cf01ce0e1c18680e103fe2cb4390886110a2142c0b091d5020e173c1c3830d165a0d9c390886110a621cc3a9867710a23a843b986b30fe614742ce81f5019a2c8c71082e083ff1da4070945f0ba2161c2f0851b171a07fc73983f51d9614040bc81c308aa189c20c8f5f1cad07fe2c380e1171a039c18687690426517c2f0851b03fe05840e2842f06ce0dbc4af8ae717220e9c585442f8b9e0f5c42887f30a1607cc39081d7156d07fe2c38b8d0b9e517c2e885e10a36398489287130c4e1d1438486210bf207542db8e47033e50540e9836107ae21443f98ea103ea3a243b940e781c20874a2f81ff01ce096447d837f878a17449a6818123aa14ec396872f24261da42c38167130a110c04892411c8e2f0212cc18123aa174429d872d0e5e161c7dd863d0022059e3af83c516e618ac2b682d303a60d141ce40e781c2084c10e8167020e058407341078ba24d34a2f85e11cc212ac31387450e123c24083416781c2087410985d101ce05848ea8e6109560fac3898745043a09648ef86e113c6059c20689e683ff161c0708b8d043a517c2e8851b0bf207fc29d818117761c4c396837f06c20dbc47d89cf07171d7c5b9862b0ada15a423481d31106023c723437f9ce6173c47d89e30b022ec20ffc1ff01c109661b389d483ff161c5c68213043a517c0ff8e7307ea3b2c0e184550c4e0d2c20c810683ff161c5c6876928be178428d80e702c2398489286270e8a1c243108e47033e5054700904506c22e440ff40e7938e039c4ea41ffa3aa398489283eb0e261d14700840b02cf278c4f386770b02136c70240e1879a1e7c0ff8a4501c207fc0b385cf070e096451e830d079a04641118587177610cc51b93cd16362144465886511763bd41b0891b122e28ec50f8a01146619dc12586fd20b640d4365817b0d06044413889a284b3173c1c3830d06fe0964525437fa79a21449688ef484b328a41b3872110c22144429850b10e605843a98e7324cd07fe0b3837103fe09642bd8ef510a621cc76b894f0cee2e1c5bf8e731d960584a32425983fe03845b441ff86e2059c18680e1096a0f5c42893cd16c20dc40b3830d07ae214c4a7867710a24f340ff80e1164e27645af416786fe059c10b89b882cf0dfc52283cd04460dfc0b385cf071607743b093cb142628f42a591f504b228fa1c5c0e1146d0dfe0b3837f042e27b4070816706fe085c1b885cf13be07743b093cb279a21441eb89e52102237c4a786770dee1bb44f188391e7e279a1bfc0e106fe0f34111837101c2173c1c5842f03ba1d8495993cb279a21441eb8acd2102237c4a786770dee1bb45658839267e2b3a217c5cf0b0a0dc42e88587158e075c0c98e7f0c0a25b45b083a902c21ae473083230e261cb4910910111be1cf44a792310ce226142cf438b83fe0e2c9598ab6871707fc593416782ce085c4dc8167042e) (ReplayFast.packedGroup 6 0x23ae03081168457082c11548e7985230642928bd0903b207466f486180ba00ec0a2886091af235c62f829d1a41235e148828f19012356684828f04f231aa466c3e711ad22e62138038880b107c20248a5883e1094a258da8914704b40908cd49127066c9564891889e209a43fc1cb045921960158fef08012186a2280a9089a4ab241ec03b028a46c241cc005010520c645488090489209e32e82b11d091fb6324902e8fcf1b04a1389aa8fbf02c408d80d68fb700ec93447b9950a45e4541476f8e3e12ba3acc71f23391b468408fd71d790eb61d689c88d87172c66746ad8d5a1dba2e6c0090b9a173c5cf4627830a1e1c94244d1807640d21c3d32f0d8507ce0048aec816b0e1c05a81f316163ce458f41f38f720e1c05a86270eb22ccc26881f31e6a2d120f9c1a703ae1f6c3688103031217240f982210bf2277467587f119ee04944bd47db82c205ac08185d11cc20edc163839d0e121372268c4d10fb6235459347db8326075c0b0816b020608843028e6113ae1c4c45188d911c6385475387f91fba41ec80190e901ee2cfc3659401167913460eb85cf0fb607cc46687f1075238547538fdd01ee13423edc16102d6040c2e88e6109ba1c4c38488a311b2385495c8f848f731f6c1c380b50c4e1d643dc8b928fb70e1c79c80b48f733ce43dc8f7302051ee63cb86d1834e1b423cbcf3516d11d6659b83870eb202d23bfd21521891d6679c8b968da30b1c1db912b0739189e1c380b50c4e00245bb462780123ce459440b58eb22c74368862702061d6405a46278eb20e1c3bf9295172a2ccc3138b928eff1b441c387590efe2e540eb8b33076e0b1c88f839d04b205845c985cf0eba3a6212cc58b04b11e2672380250ed6494a12cc2591d991dfe3ac8a428da31d6436841ff8a3607fa3acc3870f3e1d6410f8a270f3e287c0eb90f7020644ac5228605146e4ae431347598f3e087c52346bb8cee416a302d1e1279513d610e89e0870f1aec302838709ea2cca28ec76b0a391a36066891089eb1aec30283870e762e4a1c3c2190f122b0c56285cf0efe1d043ae85cf0b0a161c11089c50d1a0e1c55f8ecb07ea39cc38981610a163e1c4758671203213d4560468d844227143a0875d0b9e16140d38abd00f61a347c3838710fe13c43898abf1582398427b87588f13086439d8ad48eff3a6c081477580122ca23acd01718fd1d562bc87ec8c0b181435d473b8e4205a428588cb0fce4042302c009165200243028f8916ed1c8e0048b5c8d771aec3688ad30422290a05acb9517262ccc2e7817101691b460048b748d771e7c10f82191425189e39086268d37002451c46278b9e3a3a302c00916f1177e4a18ecc8b3f1c4c38f853b00dd15ee88a826f269d0f36a0484e311710eae2ea853a871f092c3c442e58c0e1a120d7c4f125c50646368877e82df060c2ea93628013002497040b98b9217345c14009879a4c4400440b58aee1c7c5014009816a087400440b58172075c05a857b0b9229140b58ec10aee05ac97640b9816a002410b8ad4801302d400489ec816b00242bd8191017206bc10e857703ae1c7c743816502de177c2e48513240a277c47e88f90ec202d20d7c0b9032215ec2bb81d70e3e3a1c0b2816f0bbe51542e48513146e246448a8761075602d205cc59f0af6002438f81af043a27bc05c88fb13aa23fc0ca89cf06f6189c4e941af8af6181438f94550b92167c5138195143606bc3b988e30ff226dc50f41af8d664c9450f40b5a61a50bc3a788d9016a38544209077071e066434d8eb8832b0c240d741918012064410e8213138d06462bd9455001226e410b8a1280130c340c881950af6172400486bb03ae2da4975898323f2034c07b80f9170e50b45c54009832206542bd86bb05ca00242cf8b35131e264c08c80b906f62c7c313c3c50ed20b1c43c9325149e092c31383a285cb075c57c836f261e167c59a898f13261d7c2e48577035e3bd4389885110a647fc3f9887321d207d43ab8b87019a2c7c39e89bb058e0b945bd46bb972e06460ca857b25ca0c340c8462189e23f9a0c8c1911d7617241c38b61243e138c2788b6326ee2d7a0c8c57703ae1c7c7438161079a04644d385c90b3e02e41c381af03222c5c59686bb15e1064638f857703ae3a1c0b083cd0232269c2e4859f01720644391837b0ba6163c38f85770bf225343108b1526ee4e1c0518b19031e15ac22a80f91ffd188633b84f10c42117c2338b1901f2103473187b911921b2c802873d23bd1c8e39a905909c613c45979377165506462e9871f035e0f3408c89a703ae177c2cf8ae715ca17e438f81af128a251c4a485c9070e1d7c1e287690aee3a1c0b082c722620e8c18d85b713761884253819115de03ac1b086951c8d1aee1bd894c832315dc38f8e8702de172428983d70322213c42887430e7e37dc7508527112218cc31a90868c7b4bc41eb41958af6065456a830d04260022313cfa5239d0026522898d001106562bd8627061a0654109871f0b3e02e45638ab7035e1d847518ab102c20dec55a824b1125189e2bd92e5032a084c186871f0b92167c55b893f127a0e1c0d78acd156221e455a46218e3e19dc2788f4507d6128435992c6832b51540ca8a12835f0dbc7a4939e832b51542e4830d070e28f4a2a8a33243d06467a4875480130dc40b585c90aee))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8a228c1350d35103e1b98af8878320344b3425184a20d7a1adc5c31f1e2cf4399868c826b212420783dd108a151c207835b09e621241e080af1136227c45388a110f63b5c3ec88bf0cea092c522857f08a23774584920902c22da44c981dd026a42ec85a80cd024e04745c39287252206c436986bf0a9e3bec28c87a117163ef44d1445190920d6c2078547078219d4522824b015e229c3ec889f10ce21cc44e87f309e603dc08a810d00e62da44c78b8b03ba12045bf876d05960bac15a82b72456376c21e8451211e3bec28f89108edb15fc125929105be033446094370eda0584037873d06be39cc91847a184e20bb45d7476d8afa092c09788c100da05847b892d506bd04d612583c1026a1b2c3b68ddd133a0c1490482c904de3cac9958025250e00f4359886e8edb092c07b813102660334036929105d60ad233ac0af113e3b5c2e18b951489151e1ad840f09e64eec44e87f31d420bdc1ee867506b613cc9dd889f1dae103c42485c30a8e21145c8459d8e5e060c1af42f784960ddc2e182f7019a4a1c35987770ee6218c7aa42f78b8607d40f7859d02c20bdc77f46dba17e1d843bb80cd11b91a360ee90bf0ec21ddc34683908ceb0f7420788490a8e211451b454786b613cc9dd889d1d421fcc44d8841081e10ae2e181dd217e3e4c7d687610eee03340b08674881f21241ad840f143e2c7c2e180af113e3b5c3d0889d1bee0f047868ae500de0ddc588933d03ca12a46728319063625543af876d05a218ac129872f06be060c520440f86b602bc44f8ed710ce227475087f3113613cc08c85c3163e0cc43b090bf1f263eb43bb80cd019e058435986b70d6a103c1238b171636175459d440f8bd217644868a230afa4c6c38a8a2516361754510939b0cee0fac2158547081e21821adc849171a272c42282150db60ddc12589ed06b6277a36dc8491396085442289df171a085429b889f0afe273c4f6890509f21b6c4f1806f163627924e5c21513a5218e389816106bd21862e78862875b0eb44e545ad854e21822bac5751ed505662d6815893174b4496247df804e1f7a3edc10314d504de09b87da8fdb12743f641598a420562240c4f1131511e623c848089bb174426e442180124c520d5c537113e3b5c4338873113a37dc44d857f0bb213b433b8eed035610825cac7a115f12e463d08aea8223045403981108edb1db483f4b8d842a26e25bdc9bb05cd2de60b5890f15f504d637e86fb0ce21acc15e813505cd154e5448a8712822a2a2a1c1110a851086289816b0966154c21081b090d321a45ba4b5594562c4a26cc4d91f024cec7d34b459f8a040a27cc57302d62cf2042c8410afe17042ec83e303ba2cf427c839102c608d40424b3f8fe64daa59ed3e325e514562be8a1f162e0eac28a486980122a3a28ac5c110d1091e03881dd048d0d6e3b081dd0b8614dc44d889d10821fcc7508f93217e3eb43bb8161019a1c4c1ad442d80f610b21f1c3e30a2a218a59dca1f245e2c521d5c7130e3e0eaa591c16103023a8c08143ab8756040a0b7c7130e3e05bc0814b058b96515a1fcc58907f12bf62ea930895df13c403d887310ce3b5c5774af58ef606b4578cee51d0113be9808f8f09de01ec44f88671dae10b2577c42d07152b5e7a78b288e9b15a42ad874c90c71d840ee8862952b077c54a4aa780120c3a2c1caa700122e8a1d9c07b0b060dc41d948d395ae39a2429d3bd138d0ece2788ef511a619dc1d9885295c3171c9814add8b0e37c45674ad99be239cc567c0a7158b016c02f8e00832b1c7c0ca441da1b210f420e4ac380122a0a535cae1001229aa560c9bf157f00244f04ab98b023c9a559c0f915912a7e0eb8ad88f2f2e5c3cb8ad4953b330464381271ae51d663ac8a1693f32acc5828afc93e3272c4fc43878a360e1a4e5c9f1139503861ff80e1004929360048a86937b002453e43af80120c2418689bc875b0ebc1d64a4b87d621b47508e9094931ae43614a3b89c64faa519c009151127c61d889f0945f00244df4a2b801229e2514c009140d2866092812b188504a60948c92942f171c8554a15863a057a16bc2d7101927f60c9857f1fb10ce619c89fc940701749564a01856e0ad432e92be93fb36b463f84271b4927764fe89dd1401098601f826093fb27f464a4a01999a047c6af49fd994e049465b4321801e0c824eec12b023a335247cc8f91801276614082851b11228e4518c71194e04a46af48d58ac6074a13ec27d11aa34ca4e4c7052465235e46b8d1118e20a5c6b0493d89a224f463849b7854a113c01f923491730a5c45c49ab87ea384a076c0bf05aa03b249ec93d1abd269e20f850e9307016c6f448c5918a511486c497d8b4e516a13ec8d504fa34424bdc5a51c71257e2d39050929f122c72c494d8c8a38c2485c90b181d233631283e9130a233219cc3391b4e10a463e433988461094640432f8672345c1978ce686730cb419c8cec928b156ca15427d84fa31c24a1c14f0f5524f60918ccc91eb07340de856e9147228c47a49198baa181a48bc76f153d245632288169223179ca2048ff9f8e0832357c8ad0d5d228e0968127196d1996332856e89a3228c63f812518a50e6e1cd870f0651037626882bc81b7195453b400381b6000c06e48eb822e23ac71b48fb804e020a47cc007177d23d6624812b18fd) (q (ReplayFast.packedGroup 6 0x2ad489882c728c20c6c0b084f881a713cc2b985c30bde227443680d282e338547dc8e6320f6118c1da8199032e5172069c0d30d7216540b841ab8c7e0b7a0c7c2c703e905c62b985c30bde227475080d30d721f7430a90b482cb0c2c84c41339d5a2e5a067c0cf164e05c4067c0cf16d2033c0c681030ae6170c2f7889d163e12cc0d58ead03ae37dc1bc88a1117e04641ba8993172e0efc09981610372070c0e388b120ca14a485a8713019a2e1c369816503664c3c57c830b116a186c37f86910d16107c23c41658a9e059452a8ed30496095c72489851df616ac3cc4165a2a24fd43878745214e0b72099c11906ea46342e185ef114222fc45387d9113e219c1628af9061622d436582f702ca0c1407b8fd90266063c036807d1bf62dfa0b2d38b02ca207c2ae819b27fe186419442f7a1361cac1ac42c58496437c8838713251a2dfc036867715e105969c5930f15f2392440f830b116a23d437f86cb1bf61acc5bf868b00fa3222067c1ab09660de419d8103031a15cc2e185ef113e21cc44e87f3019e2c440eb83df114222fc4338ea10bd213cc38f87b502ca0bdc32a4165861619e4789896b0b79033e2b985c30bde22743f981d707be3a8444d887b1082385428985d9278e2cf43b083e309d241c485f87130e4e1c640b081650c66033c1ac8311072208cc1628821104a1eac36484650332104c9cb45bd8ea21bfc3a1873f0d721adc35a90868357166c25985bd020615cc2e185ef11360cec420889d1d421fcc1bc81aa8b7b0cec55a44b3831a0d6e2f4833b234906ae1ad8ac6831b040c0d584b30b7a0cec0c689c48b7b428425981ab13a907d6667888703e912ce25981032142086c08184b30356374c44e8b3f144d12ce08181ab031a104619d8ab6881f184c46641ab8966040c0d5840f13de1d7c1db85c30ae610441bc8dd3113a37dc2a789ed28c205844e98547a1ea0b1c18d84f9933e092c12b8985136110466e9889d1bee26e478689ec881f06ac0818dd3113a151c4f64315822610420d5c21b020616f46e9889f10e606ac1b083772216286c5228679134906ae259885b081e16f40818dd3113a37dc44f832b070a13e42f58f0d035626344c883148bd70eec3b487b30f62246c4948a1e89f3374c44f8a47132a265c27c440f820616f42fd81031ba622746fb85eb03263c3420790b28bd70eec0818dd3113e21cc2b980091236286c52286790e3e1d442a88fd901ee17ac6f945fb96f2291a2f5c7b1020e4d3c87a878f236a0c6c5b9914d04ae473c88e45bd8436040c19d8a1302d6518456a459b86762b522a7c23d046e29522a3cea10b861c7c73c417182e2040a25cca451e4a2cd2259c4b3096e12e227cc1ab062912e625c84b30206075c7418a36897312cc228417182e243049e38b348967040c259821b263627b2259c103287a4c6c52243159ba6227c76b889d1bee1fcc44d8e1503ae15cc0b585bd03263f74a1b84b3121e0c520d5c6770b7a06ac3a58ef2896f086c4ef43158e2e06c491b80b127ba00cc3de87ef0f4e0c54381445186762b1a216c58b112e165c8a5425182fa094220dc00915ad104620d88f68677034496f424793320b9a0f7c5eb09da19ec8ac40d1842203420edcb3721ca2e5a0ecc68b0b224db20d4c6e51ae104d609a88130e921c341ab41358c321e048a940d18352076409a80d1131617a4004886283b300240688a388353153c068c13501a205d40d481e5127607647f485fa83b304d406881a902ea07948648b0a835317ec2a385fb026a091c29b889d1d422c9c59a90811659064629b8b270e662cd20b4c3dd057903462fd853701a210b40f283bd113604d458f82c7172e0cec6ee80f7022a06445c540d1885a07941de85fb0a6e227475087f311361a6c09a85c30bd213e4228816903521d5445781ef1bde3d543bb87130e521c6c081859b03b6076406680d10d6613cc35a876d08223ff46ee8600882321ec07b81150bfa28ec25c84b7132e265436784108edb16942ea90c91eb117f6a0d8b81163225ec5164451885a17ec29b889b026a07941de8b0b058e0cec6ee80f7022a114227cc5fb0a6e227475087f30d36170c27c816903de3d543bb80cd0d6643fc4e9442d8bf604d421685fc89f31a6c09a89d4885b17ec2a384f90bf614dc44e8ea1113e15fc09a876d168e13a47d684f316a610b45ac476d8bf604d485481030a6e22747508a49164e2cb4399cb1b0ed913e62fd869b026a1ccc29b889f1dae219c44e8ea10afe275c59e8fad210213e44ed8103163617543c1442d8baa3b5c43387131d9610b45a84775859a0cea399c47313bd17ee09a873302ea17ec0f290c9143d1cce52387331e6229122fdca370e664394522417182e217ea34dc775042a04d42f4800913161a6c431c473216e063c4ff8b5c8d37085434d4775826a08543ba4247966a11c429b889d0fe6218c5938b1b048d218e29b876d88e2227c76b8867113a1fcc5938b2b048e3e3c7c985d50ef51cce09a8a268a9f04d43ba454788e63fa45b44451966e064459741358a9e04d44228546826b04d4004845116b919ce1ae92cb06b1114609a84510a9e00245bb8537113a3a8444d88410afe07742e1876121462cf47d680cd0eee058438986b3250e0e04339468d819a4d448e3467581d22dea2a7c009026a2c4a2a3c5e9026a) (ReplayFast.packedGroup 6 0x4cc17e82ff020a042c4c2859d135104ce2f4879d0bca146c72482752662019c18186cb0f1e1b5c4c293ff1c9a1cbc2b8868b06be4bcc0b0852f1142419432988bf019a1acc1c99155099e1be207ec75f01fa041c4d88bad0272293a07ed13106360b1c985875f0dc21b5c4c28073107e231c39782571f6603340a38143223a05849f487e7175103eea0f8356815f0d1c9d44085810a0cec56a80fb03ba021405780fd170e485c4f640fd810a03ec07e821b0b8622ac44e87f3097103f605780fd043602145c389a113d903f62f4833b044a021473d80fb015e033c2e1818d27ca15f445583a901ee227c5c38133148a21cc76b84e701fa0d841bb88cf036a4c3c57c816100fe43343a98b7f0e7a1c4c2c4933f1d9a2e2c2d2903709a503f604280af170e22ac44e8b1f09ce21b44c9898f019e170c0a88af902c62dfc33b817101fa2e2a0b8c24b08c2250426c8f770d9601b41648305251a065a0b1c24b1326263c99f80a117160ad47b884610d023ddc1658efb0f410546455889f10e6226c43d8b870b861fa49c09007121e2dfc39e854d0e26058499f8fb31716169481e40fb96d2021607d8085015e1a4c0b140fb86762b1c042c0fb010a02bc8728693165903ee04280af16c22c9c06ad301266a2272042c08501aa0de40d386930ec24c0444d889d039e145206ac0850322086c0eb921713bd021605780d5010a1a4c51e40858bd21d84195833b0b8615fc0c98537247a226c44e889f0d261fcc7508ed7162e1b6c3bb871d0e2a195435a8f5b27021d0c04240d5946e22ac0578b6110920cec2f4822502323d9444e889f10e61df419580cf0a46170c00486b901f625bc4b583b51096211c414830f23ee03545af933f16c503ee35c84e7019e170c3f49007121e03ec5af40fd8dc20c0c18282cb0592065c1388f2c81f71c4c2c4817081ab1f0435c889b1c2a3f740c9857f113e3b5c2e1800921ae03ec07e80d50cae0c3c0d891f711f5035645688330d72139c44d8e151fba064c44f8867113a21b40eb85c308c2435c1ea80fb01fa11ec06a86570f560fc42ff8150839f21043f98ea10855065e125826f1e560d7a0c8c0af16c106367b285c31cf629745b2907682e30584525853c82c70cec56640af815e2da4057831503ae06340b180cf164e05c451b858b11561c8444e889f0a1621cc433816109e639cc35d8b5e815f033c0cb858b03220c540b185c3039e39cc0b08ec30fe6227405741cf823222ac44f8b7f06ea21cc4338677058a4cda0cbc18d03b6064418a8163019e065c2398a44832f175451a8193032e4f945a780f9039d076e18a818d1d5a076a0c8c0cf03de43940c680cf0322289a18ac45106762b5418a81ef019d0c560c68163019e175419d8b1b21ca2af42778a10832f02bc577889e831b058c0c680cf032e175429d8713030239cc2c5853907d60464455889f06ea458c5bf4197831a058c06785d50b36065c73d93e501ee03e46f28b8a832f033c455889f148a2bbc5bf418d82c6033c0c6858b032e22ac44f80cf0b1606042ea853b1ce614e41f5871309e6458c5af418d86b6058e0c684b702c50bde27686ba831b033c0b1858b0afa063410d89ec858b058482d41ef8b16065e2be818c82c707bc0cb816313be22ac44f8ed710ce22743f980cf0baa170c17b82c516bd0bde455889b1c2a3f7407b8193113e3b5c44e87f30afa033c739850302c245fc40181b083df058c51b419786762b1c0b1c57d019e065c9e1889d113e1fcc4338ed702c607bc17b8b7f265a39ca17bc5d50b860b160cc8e9c83df29140b1c1970afa4f0c44d8e15113a3a843f9884103ba11c406785230ec242fc8728f8f167a00bc38a81ef1fba058ca358391062e20dc3e593c483df00bc3b0889d1d421fcc44d884103ba51ac4178390832f0cec0cb8ad4833313b433b8edb0afa2bd20cbc57d019e175419d81991156439458d81971f1d06662be84711f1e2cf4389816103320c441ee835883330774455889d0fe63a8444d88410ec215120cbcb3d113e284455e88671dae1dea0c7d1cb1e55063691e8b8f167905c6305853682cb0b9c17182571cd5034e8ac85ee819f040c06790a10206033c2f6859a819f059459a80cf02ca05c40c78769020615cc2e1818d0bde075c1db889f10e6034c0cb86e120c21cf43a28199058e2e220cccb0f200a4ddc58641978ed20edc58582c717121d1481c8b2e831f05c40678165166e040c0eb85730b8617bc44e87f31d42063c5854171882205960c681030332075c2b985c30bde22743f983df114e1f6444d80cf096621243b483bb0efa065c9098379070a04640048991131a264c1ba817117161b84830856d0e7a05945bf9377170e42d40b08dfb0d2a026c1d341659326484c1bc85c31d0205943898af904a20c541d34199832e166a0b2c30b09e60edc2e181ef02ca2c7c3659244832f12cc0678849032e063408181d70ae6170c1bc85ef113a1fcc1ef889f10e6226c00480d3033105f61dd933d081e1d7c3b485e524260de489890c9058e07d42d982fd060605f40e181c7068e1e3c1d3908d27fd066627983bb0efa0e14a3087b502c20f840fa8951162e06640b89377163107d63af83bb267a151a0ccc7b507c213cc3be838512a22c540b8900516321cf493e41979092033c259837902060cec3af83bb267a))) (q (q (ReplayFast.packedGroup 6 0x92c0cd8177038e437c9c3854d26ba2a1a123d20902c206041bb41c7833605dc86f93870e263a04543417d82e22a3c53e90e5150505c6163817119ca1e720b8c79d151e1da486481e7137e0f7411283b721ea05c409981f520fa040a0b8c5c10ed2480c8ef86e114ca40e454540d1a67a093c126878880ff01fc57c807f01a208640b88247139e05f4558894712922bec0eb8f391e6a514c1008ae715d6040c57987d3058e0edc9f882550bf20c6491f81c6848f1e6c06841c785fa392426340d182fa069c03f822502e2034457b417d80fe05f410f8a1a82fb01fc0b8817d0422034450e417d80fe2bdc0be822482e301fc53840d3821e044c795407f87ba071c03f830b284501fe0e381710f3601fc10c80d313de27b44e389df0c0a49ac4298102838f05c43cd807f0432087c0698a13148a291c51b83b10c0a2d1203fc1c706e605c41ee80d304321f4c3cd81c7251e0dcc4f789ed138e161486a8bd90cf21d740eb81930eae01fc46489e31c2a3a9c0fd900d01ee377c4f341c782e20edc1ee85f90f361f4c4118219043e034c4dc8a131236291452381d70616080451f8d5122ba289c0e38e4922ee46d426241c7a1ea0c6418d92430db21b7c3158247038d05c60b880d301a208441ee8331061627aa198cd5106e6290a123c2570e5e1674982827b1d9618fc12341c784ae09ec706863f26560b9a0b8c1710f3905f604280cf076e0e1a0b8c22501a60f740b8817d0616071c0428b9316ce19e41988d61170a1a2c1d58b1b1f3e359a0e3c08506d24a3a0bec3dd077e05c411280d30ed20b1c3af89b10f1e1b841c380cf02fa0da418581c682fb1da486485b3078217941ee817c838f2d6ca198d5882e3034c0b8808513d505c61ee83bf0bca08941e087690ebe43244d885b30f1e1b840b8813302fb07d40be81c711d505c616383dd02e250cc06790d106d2363a1bbd4610205034e06983cd043e08645498a65137e0ddc50343cd81a61e721c3c13302e1034e3cd8387152208440698a8f137e299498088a1117e227c4338873113638542be830b09e619e437f86fd15061ae436590e503be2a2453e83ab0ea23c4c2a88a8720f64dd454540d395220eec4df875f13621b2c370830b01a629b455286790799034e2e0857d036a034a1c3ca8f140e26fc1b9838686d30da459943c187761da40f743879ba20e1c44f85512491068e04281a317250ed65b5945316d10c86190910e873702145c943998f360de21c9ca830c122a421c3c57d0cf23de42f9425584aa00342c385d10866063a1bcc5e901690d761cd835c86ef1d0495140d38cf2034a1bac5b70b4e128c16d84a086b7042c0398ada86670d349b24317a4b6441218ac103031241ba169c49110bd0b160f4801b0ee9096e2bc852a84a700f431341ef803e0054006801b0319073e0e78af683b7040c0678dd3113e21cc3a9871f1521073e0678a70836b137c27989c0809f013c52241b19a3a0ccc6bd4191a246390489040af810a033c0578035043605c20c7c3fb106905c62c591ad058e447c1ce817106961c248b79233130e14e40f382dd093a2c920b8d11f0b16511c76688b3009640b416e818f05bd059ea0c8b2481c3447c12693650f0e40b204cc2c7223e0262057c085006a033c19d85e9109202bc11283bb267a1da416390c902c60e740f481e72406444c83086d702a20124070415186921c2421740e187761da486481e7058e0e7490190610dae4cf40f481632226447c3af85e50a7e448c5c485890c22384c708917504de0382057c33b0bd208940428849006a033c1dd933d0ed20b1c8648163223e0e740f3916f01320126380862700921dfa04cc53f1166054201ac04f019e02142f4817110921d7c10d876907760de40c0922d2426162c01a8099112e41142b6819f20c21b84039911b090640ec1d385a714ae11f204cc7690132023c05183a70c260f9c31283e900e651bc4c29168806b1d7c1bc8181245a162c0b380af0e5a1cbc5b9856d03a62fe45f68034815f0d7c057835882e3013c04280cf0bd204ca0b3c68b0ece18340b8413386f20604916858b0a360edc9f892db04360c6c29d91e706461e748eb834902ce1d7c3d789bb21f204ca0c7c49d2831013e2f4833b009e08920c6d33d281505c63b38e5307f1013e1ee804e82a314fc76690c5223a19242c4935a82670b7417382cf0d8103ee2bf81931db24442027c085019e17a41db88230f3a03ec02780fd8e5a47fa027c82302c61d7c1db804f05a20b4c315872f04a6063c914404f82c61da43d9875f0a36447c3d791130906013c17f82b504a62612027c26f054a3cac012835f009e376207dc5e90f3a058c07e876902660b4c0a88f1101f6418438889850e5e0d641ab8161101a06344b440fb8ab63bec39780fa82c701cc085840e82a317a43ce80fd0266054418d82d30ebe18ac397816302e20d7a0c6c571267105c60b08ae5121e287a0b1c31b0ebe0b4c315872f05a21da43d983470eca02bc12d8afd07f215642ad855d004a4454830806b0dc205245d48d4282a30e6416982d10ebe179417682752662477c00c805d0ab61cf477d872f015e0d7c0a8838705ca2b948aa8293191105462e185d50a661b1c7368653029619c42678ae5219a0dcc50f41338bd21e743b487b30ebe146c88f839d07461ebc18d85b70782) (ReplayFast.packedGroup 6 0x27403f40d3843e01fe06e8073073604bc06e80730736034c90980dd00fe092c03983dd0f3a0f6c1e08133267a0f4c06789b301dd027604e80d2825f07d411240ef831a0092069c0dd0732034a06ec0731521034e3ce8073152205f45c94073825e0864097807301de04d40b5871300fe17842c3824b043e095406e8bbb02a205843cd851b030606ac4998b6b158e25b44b889df03ae08045b180d31bc9060e12583dd07124aa40dd928c82d701fc12a83dd0496087c8f7915306d21864709838882a3146c12583dd06aa4824739815b25520e2209ac12f0432040c2e380ef00fe05440b08135030604bc03981030f36087c0a88161026a0ed47518a36826b0544039812f01de087c8a793ef229a43740b085f70bea0f7403f824b0f3604d408185c70a2617840b5871324ca49d450390ef04b63a2c442806d1d4e3dc494689091f3616ec22f8a830ec241c4534900d14dd05ae09780ef043e05440b083dd00fe092c081824726564a1c359816b0ec240aa0b5c07315050546097807301de087c2f083dd00fe092c3cd81350bee069408185c706aa0d7c8e7871324ca0544943806d019a06ac3a78a3702d63a2c0c98ac68357281c5498a65116e2a0a0c7c36b140d03be039812f0bc217a403f83dd0f36071c13685870ba208642fc83db031e06ac06e824d062a18ec3c380ef164a0b1218ac0dd0ba2161c2f084dd1cc2496c93681ff058b0b8c45189dd05e60ac46ea41ab8bd206ac0c785d10b0e146c2f083150c761c0486e93ef065a3fec162906724da4a6c5548e10858b161c2e888a3225647bc18b849d05761de4162921f06631bc46b0432d8bd2063c89585d10a363b2c833927124da4a6c7908e01022e1b8c18189dd05aa0b646ea843d09a234446a8832d1a9d0c562f4818f225617442c384dd1cc24754739916d25362b6415d87ad058b134417c88a3093a3752136c5e90356040c18a8a831e02281a0d5c0b514f9063e05a89be82cf35e4762833c81bb17442c38167001a063a039c12f038e01cc04ec07f04960f7404e80dd0b0e174412a838908fa197c3318acf0569037603f824b07ba06ac7b887e301ba3fec8e792868357092c03b8ff7048e4cac527409d80fe092c2c6809d04aa059c76583f507b6255a0b3c5d10bc209b40b38834813b01fc12583dd03563dc404e83b7058e43d442e899e83570f7403b83b721ea244c5274073838e04bc2f0807f07ba01cc1db87d3058e43d416285f70bea17e49d6912b03560cc4127824d06ee03bc1718e2b24b643ca1bbce1f09420b6c826433181ba0b720d5c5e10662093c0d543318d0618649d6832502b64aa218bc5e10a36449c73086072552005c86e4073825e08640e383dd00fe1e6c2f0858d076e208c87a82c50bf24eb418b837700e6093c126838706620094138841702b61994921438787ce0f942294073a1ea44ac0c48735058a0b1c15b82bd067a0b7c16e827121f21afc0394317a1ea44ac0c48735058a0b1c33f8681070e0cf416f82dd00e60c5c07740738d7a03ac039844512c20cc2039c0730dc60cc41379242870f19fc87a93ad058a0b1c2c685e1049a0ac4152838f2416490c17e8415070d0e3e340867f21ea4eb416282c70b1a178412682b1054a490c17e8387088a4b341f28330870f1b8c475861f22850dde049925686630b14108c76b1c8e00941d0831f0a39071e10f812e83071d840b894311f2505c63b081dd04960f7494382df019a0afc3a790bf0e261fc41ab8841251105be0b083aa825f0e1c0b8807f07ba084409781c704960e3c1d581611d4624cc081871322a6184430c816f03060cc20b7c16f16360dda1d5c76103ba092c1aa835f06221c4c7d6874f11b20334420945925210e3e09781c7010a2d9a1c3c22502e204bc0e38085070e2c8c5b3438782e2071c03f824b231a0f7491690df06aa4824384938b0036008c0cd9387251a07341c3872f25520e3c138862b05960b7c16e89bb21f10e1e0b8807f04960f7486f81c70e2604bc04291cf250e03343a78b66838f071c0fac8450f39071e3ce817100fe0f741dd8769044a4cf409983d3264a293c86481f52832070c43c84971ee21fac95541718f3a04bc0be817116661cec5214171825e05f40b889eb038e2ccc2c585cf0e420e1c5be8b670b3213c478b8933170a0e2e47188df02c221ac43986ba870f2d9c2cc8b1b1709071e08191fb166505c60ba8171145a08920b8c3bb267a05d403f83dd058e43243af8b8903ce184431281c7049a0344047819f04de38440b8818b1bf5071e31282df05ba496c92e818d811e42320bec1750bca01fc1ee8085019e0cec1dd851b044a162c16390f52192447c5c4825903ce479c308874502fe06e40c691df0ade05c4261920e82e34cf42f285a703ce479c0c68f090e8a3bec1678b88825f1e7454781c702fa084403f824b077a05c41ee85c1137e135c44e889f114e3a8443988670fb22a0c3b0892d1262281c27983870e260e2c3b88a870d661ae416f928715120b2406680eb1f8e04bc2a1438789e60844503807f04960f741af835722a605843868fb70a32040c545818309020da4543412f9bba03dc1759091025d0dde341838886d301fc12583dd22a63b2c198d25b1335091e1af815706ad071e112807f02e205f44df8a8f0b82092c1ee84f32776227c43382470afa)) (q (ReplayFast.packedGroup 6 0x93401a421185aa00d2100c2d9006903ae075803483eb0b2c01a41f3859e00d20f8c2c90069038e071803483c7092c01a41df85ce00d20edc6bf0069073e1278034838f095c01a41bb85ba00d206fc0df006903960728034836f0b3401a40e981d200d20b2c165006906ae3318764835338bc40e40998d560372009c01301310696009821082cb004c0b241a3802648fa0ccc01324b9065e009842c8327004c488418d802623fa0c1c0130fed041e009810682fb004c4dd4171802621e20b7c013209505b60098fc682d7004c234416980260dfa0b1c013074d054600993d6826b004c90a41338026391a097c013211d044e00986d4821f004c79540fb80263cba07bc0131df503c60098ed481df004c3b540e78026078a070c0131bfd0376009862a804b004c01240c7858e00d2030c0130ace158c0308e47018e009206dc0130ade24441048df481ab07cc53840d197c62f942dd40cf9f6a044204ec09d003e25d204ec0091259021e2c98034810b0b7c01a407f8b4a4432024c013047642b2009c01f0025008e3d2801f809200d200cc2e30069004e0098023003e00644bc8009010d00d653c803500fe02d453c809d0012021204ecb1d00ff29e419d8ab50afa29e40048b13019e00d49e1889d113e1fcc43988671616213450f858b163e3ca47aa816101aa2c5c73982f7162900d603f8a7900122c4c58e833b156a00d458f407f94f201fc0048523013902be2e08510813b4f4c589409985a22d0203fc07f013228ac589822113a502665aa944d013228ac10f8b128133026458f8a7903ae173c50f8b2112aa254c0c985851e721d045858201163217e404e80af10e6034407b810f022607ec9eb87ff100e1c4c75088f3210503460eb8b2104022c6420a8119098e37940db86c701e23d6465f8b16815f20044768fdd1bc2404a04ecb1f03ae1d049518ae503261d741cf83a90232161c2e88b1500f62bbc2788c7f11da37c4809901b014e1b2c0734099945602163cd8b1280ff040c589800914f501ce5ce80091541019e03386f10dd635da033c1a91add012603982150091013e0858b06809301cc110879d00921e6c03f83dd009e019c0428b9316ce173c3b081710d661ddc47187f902de3e4a042c0850b0a019c02780490f3601fc1ee860306e62b4c5c98b670cf2064c77c93291b1219a4081816107b61a2c06987130b12197c32e85de810b013c3cd80730436290a033c04f00921e6c03f806715a601cc1dd933d02c60eec3b487b307ba01cc99e89290f362e4c0eb858507ba01cc3cd83bb267a173c87a875f020e0c6c3c789850772095c463911d019a48c41af816103e21fd476b92591ec5019e1dd80490ed21ecc03983dd0f36086c99e892312521e6c039821b1246298c1dd87690f664cf487a875f15b6041c9a7831b17da1b2c37086d7130a0ee452f8257118e296c900911d028e1f9c52c404f80921e6c03f804f00ce24fc56a8085019e03f403383dd00e622ac45088bf07761da43d983c1267a026412591131ee20ad433886630cea2b3417086388133019c03980851156227c1dd87690f66033c28d933d231a02642c4875f15b6041c9a7878f27fd026655889051595019e04283bb0ed21ecc03983dd267a033c2be918d03ae27f407b82c721ea1d7c9858163020e4d3c4ac831b04ea1e3c370898500ce0ee494b8ba904ae231c397868d2239013e024879b00fe01cc10d804f142501fe5478a910b8215f404c804900e60f7403f83db2602226c44f8e1510e6219c76b8a07125a29944988a8321de077c3b081fb01ee02bc06d824b01a22a1c2768677013a0374036814301c203ec7c0843105ba0adc0cc8a8b08160bb42d185d522d10376125928d01ba0ad2070c24b00e60f740a182ab250e2804182409d89da4c0444f8103013a51840d68fe681a3092c980889f10e615f403983dd01423dc415a86710cfe1a0476a80d101ba1c4c3968751130a4d4a06ec24b032e091c164895881a3040c83e8e0c815f4e041b990070fd219e42a481db0e262a1c765933f1512402c545407f8ed201241dd87b3267a01cc1ee82c721ea1d7c0b18adb12b20c6c083934f0772261436586e10dae2fb412b88c7223a051c3f3855280930124110807280931e7402480730c52058a024c04900fe2ccc0428a7c80ff012403f8a8f0132068c5214099843601ca03fc085072501263ce8175077601241639432809301cc10d879d077605d4024807f16660f7403980af267a0cf412690c903ce15ec723407f809201cc1ee821b0f3a0eec0ba81ef267a01fc04c90c9058e1d7c2d381e71712064488986110b123844341826f01a205a204cc0cf14f901fe1ee807302ea0eec10d80af013201fa057c62701ca0934862409980e6086c1dd817503de4cf41ee833d049a4324163875f0b4e079c72380e10a7e444c1378ecb1c260aea03fc1030312033c0b68a0680931e740248b3300e60f7410d879d077605d403f8a7d015e02643af870104a6037472582750c3502be1ee8ae9015e2aba03fc1cf00fe19e40ed404980e60f7410d83bb267a05d486482c703ce2e241c680ef00920262077c103039e1c9403f86791b31037631380e515a1034e729876506bd02761ee92270f76058403680771ee101fe1b9915d144d01ce03f821900fe02743cd80d300e61e5c522409d81a6) (ReplayFast.packedGroup 6 0x1cf42b6855b05b6092c0ea81ef0f661d7c0048a8b14ca099c10a842102c60b2c0b8895c84cf138c548892b125e0c4401b8a8d032e047c172826714e100de07c84e30b8e1c7c81890af0ec600dc46488cb1c2a5024731903f1d4241ec36686cf08c6145c1cf8a6084cf19e46c84263945e13d20d1c1a3248e009212fd1a9014908c61d689cd13e1040e081820b86aa0ec20e7d1cd0e69069651789d083170d5c1d8412f84520cec580402d9b6a00b46d4411195662dc2081c32f256103ce63881a51aa10366355869f010901ae02c802480c728bc00f89e0800f001c28d904300c6102424983131801018e031806b11f1018e003804d00c6146c821855f0aaa22cc4b282ad08b6124406c8c0080e327a41868071095d01ae003804d00c6146c290818a80c7001c026806b00c6146c290891c80c7001c09788b30a36040c031406b800e018c28d9043046e12442af855508b624dc0e740638416001c28d825f22ce03cc1089043046e14840cc80e9003e013432885b30ac608a403185210abe158c088806a8417001c28d825f22ce04bc0798211208608dc290819901d2124c459801f009a19442d985b10a3e157c2b1890904160e241098347074a308c6008bb9237201ac5f9828304621bd41d7898505f627e4616420b8b66146c2908563030e088c1ac820b00c7018c331897f0419082e2d985b10a3e14842af856300d6082c8e9425f800e03cc28d904309261e12079c007003e146c82185af0b4203ca097c12f003e097c003851b2086194411b851f03c61ce413382bb0882098c5a68c0718821bd461d42678b5e14842d0844301260664253412f803e001c28d90430ca208dc28f849103c6086c39c812f04c62d346038c3d0dee30ea12fc01f0a36001c821855f0aaa0a9415183b908b5040e20488f881e70ee425340079802040c003834d181e03cc14d8299050230845f982ab177103ce08181e3003e001c1a9851b04be099c1db810303c603cc00486b914e9099e0818007069a078c607801f04ce2c0c0048a7684cf0a644908bb881e7099c5ff80f30432308a133c8f1184503ce0818007069a303c11b83b70206001c1a6835303c603cc15f8019083e157c2aa8c0104ce116493b8bec84cf08dc49b87cf055630645df8bb9184e2f2401980b3053246448e0892481e7007c0798c0f08423004133851b04bf472461440f3857e006449b80f3089e073e6008c270dde3072079cc01177e2fcc5dc8c2701660a0c1cb40079802107c11b800701e62ffc0e7891f0432097c2278bd118322f246118c1d006e18d425884751022208212fc21901b103ce08180f311f1001e08183370aaa157c22c8007177e078c10c8fdb04bd0cde60081cf11ce0cdc0a382370a42157c2aa83bb08a90cde28d89e90206146c00f81e3066d03ce1db80f28777023409a433786160c3457f41cf91f2040e081864f0979040e4ad8103007e146c0e7927f055a098c47389ac84c726f41b38c0e839f073c081803f046e148400c8263012207c40124263803e157c2aa810327c2114c0a490208207007c2aa855f08b2191428f851b0e6e256c2b182631bf6146c473890b0205098e2aa855f08b20abc1be41cf91de007c1318045046e16c42d7851f0abe15540e7845927ce191409782110d62147c4c2879e839f098c28f851b0abe15549f08453028a0cdc0e787370a36308460083bb169a0c3486843378abe15549f08453028a300413192b518420eec95a82630a364eb437983af18162f4c1ec833716950eee3798c4084bf308c12f8c00876f007c1db83b98a021e921dbc5af0b42128410c84a28207040c529800914190a7e14f894a867b0d7c19e83b0836b0edc0da84e315490ede0da89c2876b26f454043b1937a0eae00f8b28874f0bb404243a18ba22b720b3c24702cd004e11d8012873f171c34c425d84ba06ea031c23900c5026611d809884a30dec128423d847a1c2406e439b856623121c3c01f0f45055e19e8d790312055c893425980b2012210ac597084104a610a81de823f0714730834504b1046e08d8c7f023e0e1c628411b823604a21ccc72d11010e4e00f822286770cec53940638176018c012438f82660e921c4c55511a90e1e3c68a188133197404c437f86e228a21bbc3770ee61bc437a863c86ef237c472887310ae1d4c37b83d68157107c0554375838608b21b5cd29084e31921b4c0f10f31048e1468c76823f049408f8c468237048c08d4129992e04b4094435b9fde327218ac293062a0a5c687407180e22e92196c5e3097d0c5e32e866305fd0c5614e829285ef002454542e785ce2e8427189f685cf13cc26f89f482f305e4012424180560902171ca7f00122ce208dc78d192e046c65542e1a5a22a120c5c34d03150b7e00f879e850f19bc06e41a5850e34ca01ac1a500690b761ba803485b743d401a4199833200d2169c2d3006907be0f7803485b319cc01a42d5a50e00d2167cae300690b364d880348597293c01a4107820e00d2164cbb7006905f60be8034858f28b401a42c586b600d215bc989006909b6422803484b71b4c01a417182e200d203bc077006906ce0d9803484af3ddc01a416b82d600d212ad2430069093e87f8034849b431401a424ba61600d2112d325006904d609a80348443231c01a421fa33600d210dc6bd0069086616d8034842b)))) (q (q (q (ReplayFast.packedGroup 6 0x362a014c02700ae00044e8800901ae000c019847122e636a2013c07f19ae09dc02b80011ac6009c0178d8b008a320c0298121053a23f46da8211056e191460f8d4b068633e411980b704d635fc01481ac808b015c013804504ee1b2c00080510422097a028c057004e0004076802f1b16074413b800100ae009c02294451ac6308c6128d4b00a236d41428a031a8101460178d8b039233e40e882770002015c0138045288a493c6de807f19ae308c6128645073609ac6c08689104236a420f86ae805f358c14d8299050236d40288c82804f358c0138c83005e362c14d82811b6a01461558d40805f015c0138c83007e01fc66b8d631972047413b8001003e03fc13092a506560d0c67c8d7f157e053c11a802f023a23f40588e4f0f921f843d5817300a2069c05240ff80ae1b2c32282e6804f01fc66b8d631972047400c805700a60a6414e8283004e362c6da8d410c8a198c1748c1f19f209dc03f8cd7197202c402b82370d96007c06381f501ba03fc1a1832081ff367c00088fd1afe08d40a787a90f9a03fc0fc82310e563b4a03fc07f030a320a0d6c943104106166b18277053a0a0c6da87b71a8101fe13b8057046e000402c803f015206140358d63035a36d4227805704ee06146b1823700d606b46da821100fd06b60008277007e49a40cd8059015216446118c25050a4ab46a0407f80ae000401f9269046e01ac0cd8059015216443658c23184a191440c843d089243640bb856f27e625f403f921127721c3406e418580ae000413b803f184630946b1801905d6350414282811b6a362c1cd876480af348c02b8081035a09e4641805903be09dc6118c25107a36d413f8295030a350213cc28f1ac506b604080571a4600046b181df04f2350432d81ad190600ec47091391b5211c412280391012107c717901b1c3a072c6c541ad84f206b46a0427980ae0bac04241ad83be358c0408d232682127c0d64129899e4872040c1291ac5015e6b1812919ae358c02b8c830242348c147802b00a6077c13c81a701021efc40581ac84f3133c000801f243a08b20d6c401048a36d42558da8830b16b46c540579ac6015c094c6ef1b5d015e0ef803b010a02fc0b884cf00ae0174012801f00020ba46ee921d0451015e094827703be335c6918d4100ae461440a880b099e00041228da90926110c90e850e8253077c04280bf1ac6335c69180010252350402b8279230a205440582450a1236a2094c1df0076021405f81710002308c612805d246a3e84012844d112500060008dbb1ac604a40ef86ef028e36ba094c3591ac600046dd81291a820c040c2827705060a1464181ad1b690926224868a835b1bbc9508dae830b0d6466b80571ac600046dd918b10361f0c3e886ef1b5e08440a48c8306b2335c08c8cb901621a7400f921d01fe069c25d412983560b9c000c0011a8204a40d58db5000235041768019028e0aec6d7412980020e9c6a040018002051c65c81491906009c6b1828306b2335c058801903be0d6c02b811906ca2494040841f034e253415781e30252362c0d68cf905e20c3c4148249029a06121b2c7bf0f861f1c4168aa70fbd00061ad83590002052c0ef82b1122900066d7835b06b2335c6b181190286320c14180e9114a0e2469182110c8a352c45487bd10520004492830f0052002467c8c1f1b160d944de81e314e10e2614180570056020c3de87bf1c5e202c270435b9b6a0e246418d6302920d6a178c3cf05e2367a1c4cd6306b2335c134881b0fa21f0c1428057023201b41c48cb90296077c05893dd05161a7407f841f1b52069c0fc8e210a0a089a1c4c14706b71bdc6d74359828204e400c8daf1ac60bcc3778dba862b1c7c2e3915e844f007c11342878ac20a1a0c5cd79031505a62c5911702d10a8e18a82a286a738ec9b0406b807602ec0354261855a09821a3c03106b50cee34f8b430dc50cde6af89391ac90cc689582da86330c64012432f84fe34da189c3130dea0cc2189cdad0de6357a173cd631b6a1bb46dd42c58de20aee37b8d62850f157c28f8286854731ec6458c5c84cf16fc8a041dd803e2a120bfc17f03ba2a7a0bfca9514cd05e60bf817884c703dc3cc424d804e0202125c367150906ae15281aa8447007c434412981ca04a2009c1e507861ecc00983a2836b06d400482e6842b05b40b741ef86a238b20e3c3ed1d2a15d20cbc005237505c611b823b010905ae1518bec823f171c77e41119532135454d410780de2a3201bc3c5267a1da43d980c705b60e8c18d85b3006e26140e38107058a093417e813504de031c1e282fd003e1e3c3af85e50f4a17dc9ff4107878a0b6c18d933d006e26140e386e104961da40f782c7003e1d7c2f282290446163c083811106f608941658171265e099a088c01f058e08a4111858f03de031c1d185b311d64ffc17e41078f1e00de10a801f078a4cf40838769058e08a411185f904c6031c1d185b720c215a4262873d0ada156c16d824b03aa0c440f7897312ee2ddc542811116e22b24271816b006e01bc0c0811f03a645f4669416b803e15a42b6855b078a1da43d9875f06c2065c576830b0faa2db40b5874d0d0a116a0cbc3c5267a1da40f787b303c608941658171032e099e6e591ce842b007c1e2933d020e1da41638229044617e413180c7074616dc8308569098a) (ReplayFast.packedGroup 6 0x9d415590f90046018c35083930146049427885f90bc217d40608c3518061bb461c400d837609044ae86c50046021430f86170d420e4c2c781ff001a0824149827506f60c949d8833f076100360dd80850d42008c12083930b1e07fc204895d0d8a188c30f80d9019a0034194822d01da49e419f92cd23020c04a03915305c60bc44de82810e9e03c2006c1bb010a1a8401182410726163c0ff84090d8a178435180d90d1e0e1400681f70086372c7d2832b073e03042af8bff08da0b0c41086370bf203421cfc5f500450af627584e3170107fe2f085d103fd003631181bb0c3e021430b824112ba1b1401186a101b2475415e800d01760e3c180832504ea501c03b42bd804617e401183930b1e021406c81bb0482257415e90450c2e115495e42bd8c2e501c1808117259a4af2120c21b010903460318557241604944fd8c7f01a201f412042a3843644e214fc6171c96235a149c2bd00ae048e151829f0526048c631439b94ca002411a43979ad2109c6b643898e3e01ba1c1c45902490e06004807a86b331c41ac8d6086670d3c199437d83be191c19c437585de06ea13fc65904fe44221b2c7ed039a125c481410198f23344029810085330a646af410199a2351c0808d8c853331fc14c8d8686b70d9437a835a86cb0d946af437381ee0e1a1b2c6e91b610d6e3738d648537276469f428985360a2469942859b1235441428d3886b3109c6ae433983be49ec0dd409381260492196c377243d0c8620a81248637163409242fb85e606ea130c261001229a2014c2b30461007e00f802882ff007c0bf424b803e092a0f7c01f03dd044600f811085e3007c1da42e7803e245a171c01f05c501ce00f807285c3007c20d42d9803e0b62166c01f0b050aee00f88d2856f007c4c5428f803e1732146c01f0f71090e00f824283db007c0f64283803e249a140c01f169909e600f8ba684db007c1be4229803e08a2135c01f1691099600f8a5084c3007c56f425f803e2dc2126c01f070508d600f8ac88467007c55d4231803e0e02116c01f079508ae00f8b748413226415c805683f30c6c1c7412b996204ac6a841d182e2127404340078a36001c70f409f813e04920e6c339036b115c09241b1803e2a5c0048b98835b028c09241a5960a135460d41a188ce061682f812482e71d7c1e282cc80bb007c0b98a85003e05cc5bb812902e601740bb801f00de27cc51c41778426008a02ec0230426017203dc01f1471017600f802302e6085c4f0807b024a13c42fc85d10b0e31fc1d08df10f1e406c053805d134501ee00f802302e6085c4f0812500f628e20b9c023042600245038009004604941d98217137d04a600f826d02522d72017c01f005d04a61368ac2822b0454094414f803206ec09bc64b0d8104be35c80008253146425686e10a810496526801f16d903fe00f822c81e3007c5bb40eda4ee178493086470ba203c40ff40e1803e17e43d240d5861a487a05bcd5f18e210946ae408f803e0a9c1c04081803e138c54d407f847a0382038c01f150a2a443dc82e107a2213c42888551d4e3a84763807115421b0c5564071a74e3f0c507406b83e237d202bc01f01a9014600f8b6e808b066c0bb81d280770024876403983ca0f0c1d1402f8e462a0a016c1b119e900a61b783731411009e03785c910ed000600f802700022b02013c0271b76000461181711ac6007c014802f005a335c090811d190632e401d8039112236d443f822d0452362c0de81cd05360c3409780a3011e143407386a9065900e66b1802d19ae047465c8085017e348c0908c83000243e46b1802d19ae047465c8121190600ec0138dbb005200bc00f81710002308c2388493092a36a443f822d04520dd46c581bd039a33e4a31828d00e200e41868525083e04bc6de850d011e0cb425a80e6805b009c6dd82f3005200040138dbb005e43ec00c849305f2350405d8d6305f613042868471003e05c40228db5005a0a14641806b22fa0c340d081e11dc2028c0974045805200040138dbb005e43ec24384950982143400f8c23184a197421d844b0452081410488830d4d00be09480298052009c6dd8d631b5e04ac65c812519ae04b4641803b000244e4238830b058a13c46da802f0426406c09b8449056236a401c8d22805f02ec8be82f31f16021422488268053358c6d7812519ae007c0008229022a06d2013c08100ae358c01380291a820a9401740298052320c6b180450242335c028801f099e487412140519ac600a464182650d96015c02281271972084417f4027804e358c1868044804f007c2678027000248740974045803e009c00081a50002007c4f080451b16007c0148c831ac6133c01380570d9600241e7921d1b3e0b9c1528d412682015440a881b0f8e1f0c0288cb90422090c180405180021f7c1268cd7034e08aa022c0570d96011415782e6808b009c000801f034900a600f80571ac600a4158802e8053011402c802900321b2c41e82e6808b00a402b8d6300024dbc6a089b7005f1bb46da40299ac6009c02b8211197201146a0865b005e0ab40288cd72312047405888150f8e00a2028c00100b22602022c0570d9600044db82e6805f015c1088cb91ac61b2c01788150f8e011466b811d016200a415882e6808b015c01f86cb0002016417382b1236100be6b1865b1c3a)) (q (ReplayFast.packedGroup 6 0x1acc0f1814d03760b2c15f80b981da0024009817f005e06bc05c802301a21d843bb88d911c621043fc888d07223e4c188816105b201bc38985c500a105360d2840d035e0334359800900de19dc0e38050816f015c0f181af00460344009832b001208940ef808502e200bc0bf80cd028e037c07282bf05a20cd4076874f0ec242fc18a80b70fe2061c1878841029a20ac8cb8390862b078c3a787610e2607341af867106c21d6403742d185a210148ea89b5211a043a168c5d10b0e1cbc303927302a109e61e2802e835f008c0d281af09b603a41d0832b0012357c65b87e5064a09dc0f1830f234e347a0b2c60d0c22076c0b241af85be008c07483a1034a004c01b802301da173c2e985db001200bc0bf8761035e129425382e308be01bc28990e3142d08563b482de835f03b42e786b30046176c01787610eee238c3fc8f9302c20e9c07686b30b9e1d843bb88d90046174c03783150a260fac4d78860834b008c06881ff05be03b406d81d7034a3c2c03741a5804617e401185d10b0e03b42f0800904be042c7f985b708ce2c940b7c12f040504a601b802e81b7004c1cd4015834a00ba009c013042e008a009c013040616640764013869603b401185d30bc204a4037851b0b0e10cc5dd82790e2639840bd81af03ca0f0c009933d042a05bc2da801505a215ac2b6819901b506be0118e6102c2161c33b84f1005e3e4c5cd87f5064a45240d781e30c320d848a94279804604a4037858701da0d2c2c0867709e209e40178fad071624ca13cc0230b0e10cc07685cf0012004c3ad876904f23e1a1efc4f11b650d2e011834b07ba04a403743dd85c647ba1a5c02301da1c4c094834b005e24cc0b0806f074f0b8c8ea434b8252008c03782e305be47541a584a8825303b40bb800905be01ec4f9812881cf05b46ee80e701260e9a00ec0910049004600e8011231e021a1edc0c7005d043649e88a3021a463a1ecc19d1fc50f5e112802e8767067c1d943d5840e04921e9c4f11839058e0238162822f064c732811687a315742b58312857304940da82b90482410a1e7c085093a06ea1e6c21d130604921e5c0bf231d0f064c180aa877f0c8415582f6865b1c8419643bd822613121ddc0a703c64a9a1dcc3771b6502a64c1856f01520a8a1dbc3210556132a1dac77301d90ece10e856e875f081c18943ad8642132a1d3c16d004a087482443a5824a24d417b411982324f52054c11901510e4e08c89a6814b046405241178232045a056c119015908a608c822881ff046407f42c382320e4a031c2c300c50aae1558062812f025c03140a18142018a046c08d00c5027e04f806281d303a403143a18a0a018a1cfc4ff00c504ee09d8062828305040314147828e018a09cc13900c504fe09f8062829305240314145828a018a04ac09500c5042e0858062821304240314217842e018a045c08b00c50416082806281bf037c03140e581ca018a0a1c14300c502260448062841f083c031413d827a018a1cbc5cb2045016609e805887131594333436598aa06d218ac5770629055e19581568153107c054433f883e101a19ac41f08050c9620f868a824b116c092431388a6049217bc45502490bc6220812485c70fd409242cd87ee0492161c50302490aae27e8124812f025c09242a388720492050c0a102490a7e33f812485371a040924289887a0492142c449024909d621f812484cb111c092408d811a0492048c0910249026e04d812484831624092421d88320492103c4170249080e519805083ff28a403d41fd84ca0024505416582e205920fcc00900a107de0ea838883eb0494283806283ab1744004859f0e420eaa0d8c5010249056618980008237046c0a5c14b00c504d62f287470add04ae026813306a5040622b8125020204ac1cb8c748257108c2148c728203115c080812481e3080c07841019ada31dc2128d6a81e3081410380e6807700ec13c40ed9522002407840d989f60492068c21d00c503066d18d1d066a35ea053c1f50019028e14282890536358202ec2f704bd016602c803f014e1404052898100c601740f18219056e04ac6c3405d80b2260401f80a70a02029415881e3056e355a027cca1191e09a464d40438b22049201ac0dd01de07e200bd33d006900360dd800d028e00340dd81430046010c00682df01b20c0c1e2899d060206ec06f86230c3e021430b817d0bca005c08c860f043a17d4027928325260aa409a85211c5605741aa82b70202361a027c2df008600342fa85f7043a03641818791010a1a8c7ef83c50752267430b86230c3e06ec06f817d0bca005c30780cd0d660a4c1b08231241a4a4c09a85211c5607540ae815905b2115c38983eb0736013c02e8b61170e1d3c544405d88fe135416681b10e9e2a2a027c87110ea385443981fc808706ec09c800c80370f1401a401785be06ec00680d9002e04e41814017879202140dd804302aa1a8429085e5001a123431180170036055435085210d4617942dd804f0bea089a027c179043a175a021c62301b202140dd8043001a013c1808135235209bc14f8056801b06ec042824101b2003416f860f133a0f2402e82a3227643840708944801b06ec120895d010a008c06c800d060602ec151913b022e4b3404281bb0c2e4af41b2400d8482036400681bb0c2e257404282a30602) (ReplayFast.packedGroup 6 0x924278867b1ad9026e0f480e3036e38ec00c407d80ae0c2c03e8c7080b7012410a82c7058501260248215231a01343288007046e016c031848f090a0e840a4833f0b7607940998061044d022692792a51d9d0186026865100fe067c29d8181069e074a02dc0e900b6052a024c04d046e018404d821524260134074918d000e38ec00c8105009101860a080e9042a46340268651000e08dc0c885a703ca079c099895f00c2019410d8227012215bc02fc0f705bd016e09e918d000e085416f81e301d205240448e3b0492013411b805b00be06dc6ea80250f261eca02fc38f27420c6202dd18d000e01343288237011a016c02f833f0baa03f40c181350122008a044c0e9009a194411b81e50266257c046805b00be022410d833f01ee3804113419181d2463400382151c76093a0c7c70b0d59002600491ae80e300240384081801202020c4c009068d007e004801e830f00240c74111801204420bfc00905cd05e6004886482e700243b7417180120a320b2c0091c9d0536004885881af002406b40038012000a07ac009154503ce00481dc81a7002455540b9866e36b43768db0816b00646ea809585e6046a048c31b0b0e0cfa03fc0430b160cfa037c4350add009e004824a803719f46c4400b83620e1a004c027005e006c01180910ba6002c00482810e6a01bc07685771f5a144c2e48c2b11b2238c430888d08be149c1f585f91f221d3a013c023001617a405a80f30046002c2f480b501da006c037800b004e05d41e280c70746079c90191fb23be1b2c9da800b0046006c037800904260344119826b2812221417040278036002c00481890e6a01bc076906d0755006e011800b012a034c00d8e6109ba1c24079401b8046024400d86770b0e009c48c80b90122009c1fe80230b0e174c9978f8b0c1a006c06980950a36002c2f08701086a0cc41e3879102c9009e011809101a6002c04a81750b0e174c03f814d004e01fc0a680d3012a008c04885d300160274938906701ea389c07b84a902e213dc23384a3058603a20b8c00b0e02006c01185870a36178421a8165a1ba15ba0a6c023003619dc05c40f3878a0b6a03fc01b0a36008c04885d30bc2002c2c3914921b2419c0a981b92241006e28d80230122174c2f0800b012a05d40698f610b0e027417183dd074e49c483380f31c4e03dc254801b05ca01fc1d9817880ff024401181b10ba6027416180e90142128c0a585b712c60bbc03f401b81a60254005802301220f74079809d24e203dc83383a705c606c42e9851b0bc205d47b08587036a0f3401e801a81e7008c04883a705c606c42e980d3001602540ba8587265e246425281b501d2070c12983c70585034e011809101da00bc06983dd0bba0e9a069c0ed005e1d842e780230122161c29185d308e219dc2c080d30c5a4cbc97c891907fa193c00087131b4e348435a8f8707c208bc1f987430e7e2252069c00b005e008c04880ed0b0e146c2e985e101a6452486c861920ce13740b081532242075449940d3804619dc00580d3017302e406840d3856e48346c4409b820a04ca04ac02300160de2048c023012217442c3800b0bc20024076828f03f21ae41d592230002238c592926f0ff22cc2048c09101da00240378f4f1112237c91180508123002400583aa804f0f140c8400b801603b200ec09b0039002e00582de802715ac0de812480234ab472480910249002e0058013004e008c00882c30362178401b81f7005e24cc3a78161019a02740b288f904b6228c07b81ad11ea015c14481708023004404a8023099e002c02b830b243d02de2758050812b009c0a68321016e004407981bd03860254011831b0bc205cc069865d120e43620b9c00b0022015c0b8c30b02d719e46b0414d8022015c005830b057a357a079c00b0022015c04a814d0022008c013831b0642049417b86430d0a008c013831b0642049404a800b0022015c185866301e5053615e8298802302dc04a800b0022008c013831b035a078c0d98293008a198c14d80e1014e03741cc816b074a087401281f1029905ae1288709059d0536a138084812b0254004807b00160dec076805706c2008c0fb86790cd21d4c01788d1117e0b7c02b830b029a0af43708172829b1bf436581728263076409240db8fae22fc0988f950dfd009e013800b0026036c0c082c281b702dc01380231cc2475439685870ba20c8c0a6851b0bc2027406d414d8016015c33e83250616358206dc1e306f6029c1aa80dd233e09c486c88db033610141648328804f036c0058023004e015c33e8325017313c45cd4027801603b4013816100de078c05b837b239e02e2013c06f0e3e19dc27885cf03ae3c3c01388851116223c2a8854d1c2a380c3fd81fb1d4a2ae205cc0ed0e3e0b54066874f07ad02de1c080958016004c0d382c2801706bc005820281170d6c000401585da028a005c2df0026002401b817f0046002c0fa80ed034a00dc00a4035810e031c1108035037605ac8e2400b8046002c13b83250cf6069426d8b9a8017015c0f181af0046002c0a1808b012a021c0ef81bb03e202dc0f181bb057e077c35982cb017102de2c385d1265e043c20291d48017015c0f181af004602dc0a685870ba24cbc00580df01ca0b4420289b51409002e01181e3035e021c0dd81f105a2002c1be8150829b))) (q (q (ReplayFast.packedGroup 6 0x28e296852f067901be17181d10082146c11680e90bca03dc4c181990232066c86c806e80fb0104005805b080a44e405083cb0601009e003800b00e2009c00382e9014e002c003805b079e1b040424071808e0104016c1bb05d6046a013c071014608e4005805b000e029c02b827104de037428f80af00fa02d40f880c7040200946ea82a9005a055405b894f0936178401340b79c6a0c9c08783b0816b0f3c18180898176463c09c407d800e029c11c827101ba147c137800b03be06ec0f880c705d6046c153802d27de468403e8327076101f68c680fb06a500b619e823d005a082a038c2390016016c00380a700ae09c413780dd016a0ba41e483c3010a01940dd83cf0d66011c03880df00fa1c1c05c407d85ea0ba40dd804700b60f3c20283ad00ca08e413880dd0a3e179c04480b700f902e611c827101ba1c3c0c580b7854e0432038c047000e029c11c80dd231e009410b820f016e043c03840b79f6a0c7403840b5800e002c02d80a7047209c404d82de815f001c387870701820ec41ab82a91ab636843768d9c814708e4005805b000e029c1d480a300ae09c404d817101de0b1a051c0a304e2015a051c3a90472002c02d8007014e037404d805704de0aec063839d01de0c7c0b181ba813703dc1b4405b8c92190c6ea400b8136002c011805b03e9026e003800b04ea008c0d881f50c92178419c80470812463c05e85d116490226023918f017a11ba03ec5310a660cf2032c085081206ea02dc00705a6016a030c00703bd016e0ef8085008e0f2a026c2ed0411002e076800b02de001c3248019880a011c19c400b85a6001e01185f90032002c02d804d000e03b41d881870e4201841ef82e280c303b41d88721077202dc6d9404d80b6008c00c80070ca2013400587132466018417183b1030e03b492d80010d7201441bb80d480c3419c20289ab09e219dc5cd405b80161cd4005801901da0ec49068721030e363a003c00b01da0ec400c804d030e1c84030873500b6002c4598651009a008c0488061067e028403e904305be05d4074811b0e6a085c2f08007046e049403280b502fa38ec0958ed30186057203ec29f07a901860058019241a0182035c0b9066e1bdc3778db680c3018400583b10032061c0118d5124321bdc6c4406180160064011865101da0ec43908187047e19c43a988cb10763a840308e611c4e1eb43b986f5243101861d881610681016e4b28d8e80930adc6c34045843a024c13782b8807715bc2dd83950f2a063a00cc019004500de49e80e8804f179c2d4822901d2129a00cc01901a2178400580ed07621944026807f000e1c84013833f09e219dc01d8f05037200dca38403b8cee13c4328906722922e6a01bd0d92291009e00580ed07621c8400c82e303621cd401383b901e5006682180230ba2006401b81c526c900de0038651009a101401185e1001600644e480d1280a0c8400d82bd243d006e18680f28033410c01185d1001622cc328804d080a06b407683b100fe08dc00c82f105be1c840ba80d1004e31e400d8dfd0692074c3d68169025a049c2a5401b9b2a04b46ac4019801622cc328804d00fe03b42028023003237f41d88721004e363a00cc1ad006e074a00ac0d100ae03cc008c36f060e3542005c00b2086006c00a85d10666078c02b8651009a1014120918d000e00648b09173037a004200cc00b2086006c00a85d10666078c02b81811cc219440268405048208dc0e98061008a00940f8803b0c360bc47ed9283060202ec00c403ba35600de2fc80128037005400d8237001619440268405208606040f1819d0482463401b81d306860ccc06785a707b20e1a01bc0572086194402684050482001c8b091730396004600880a28037078c02b867901da078c02b80f306de088c2be9301113e21cc3ab803b073600dc057802e802b078c00a8057003e03cc1848d5080170124005801583c608c2005c0150092002c01781e307d6006c171805b042e015c00f867901da018c3fe81950fb5018e07689ad02fe047a02dc04901e6078c02b830b03fe0db46a8401b83c60c9402481e300ae19ec00f8d88802b012402d82270212005402481e300ae006c00f867d00c601a61188d8880c715742ad81e3231a01f200dc651009a005419f804905be078c02b808900c61d1c00f86870035018e024822700b603a4031846b00d5018e02680070092078c8c680150782194419f8089044e015c11b816d0326018c078806900fa186a031c04d0092089c11b816d1fc60b7a00ac04903c608c402d8049044e0b7c0f1810900c60b8c02b80e9009a001c11b814b22ce099404682a301e2026c23580cb05ae00546ea409b846e064c3c8818c80fb001c21b405b81fe012600581e30046034402b830b0092078c0b5805680930c94024918d000e0b8c0ec838d033606fc194909a8093463400381b903b1006600c80c50235002e02d8237009a484c003918d042a026c012819f03c6194403f804901fa04d40f9810500fa0ecc10e80f703b2002c092410580ae08dc02680250ca201fc8c680071306041407b828281fb015c1859213046e0134012849301fa067c328804d00fe4634003807d043a04c209ac1e300ae016c11b804d2426001c8c68215013600940cf865100fe012400c8491020a046c03e80650261041618580fd803a) (ReplayFast.packedGroup 6 0x5c0da820909e20be4021401780960864359802d0d9603b400880e1005211c4036801709e2503c33b939d0616370469588bd0c4201d200bc02d05be1e2c02580230bc20124030848d03b61b743c780e301d60044070831b079a005c02080211612081401d404181c603ac024804b03b600b416f86dd004617840708011063601843c783cd002e1e2c24682190dc203c400f80450082072c19d91d5039d018600880e10052157c1e9803480970044070815880930b7c3c9802c808700440708029020231fc0908364805b0044070806a803f0b0c014401b8022038400ac0350045004600880150462007c00d8029002a015c185801106c219c4070832500860714011814d074e018c0bf83eb25a60bdc468832104be020407c80da803f072c008401b82ee005400880290452071419283a705be03b402b830b06c20cb41d881950fb61ff4094401581da00441b08029004600541bd83b101e60c34196401580520b0c00882b300520054278804b061a018403d401580220acc01185e105520abc14f829b06360b7c07080a70792005417e82ff079e02140dd82050f160bdc2af848c802b0f24070823b03e2026c179811b01d6039a008c0f301c200a41868d5f00520c346a88421005213c427183670762017416f829b231a0044021801501c20684190878f05ee0b8c04e8077022606e47f54011802a00a400d8057002201ec03c801f18f1004600d80290022015a00dc01501c200a416f82c3022a006c040807b00c20a7c14d80490792005450280e103c60eec84682b5013600b417c8ddd0331006e0708029061a357c6a884e306e207f200ac029003600a400a84f10095005600a8029035a03cc186837f1aa1005601480570616005407f80ad00ca0f74014801f002205fc6ac40658052015c18580e11fb6068400f80110102354a00ac015004501860708b570051016e070800711e21292025c0e11abd00d618d8312805f00d40174039807200ba022c38502b9005e00b802e80830e149f7403d826600ba01dc38503d500a601483a1004500a6074802900d600ec0e6814b000e0bea01dc0290046034401e80a1007500f603587e505be1b8402e403b80ae19e400f8068805300a401140378b4216bc2514029806e00a447880d10c7e06ac01d82b10eca205c18b81ed060100ee0148007006e034407686b30ce200ec0f183b1030e1c8478d403b8eca0c94330831b05ed00a606880e9010e00dc10d863f037607c406380410052017c068803d121200ec7cf87812292028201dc0d1007a174c2c38df1158a085c0128045007614e2022cac50b0e174c2f0853527de054c4218f21083a380201ec33d02ae00f41d88045158a0542022c5b90679010607481bb006e021c10d863f029602d417d80191086098c16f403781d2018425240279306046200cc00b000e003c00c8027008201c444c402780160064007827700b6001c05380270c3200dc336866b008a46340258123280a08c2025c007001e006401380a7006e463413982770016016c025826500fe02aa025c00b0032016c0078277004e186400380a7006e011433582730cda18742b780650376012c01280df11ea0292032c007043e012e0cd815302b6023c0814045800e148428d821f00c900de30e82770016016c0038bd7113209ec4028287006e19bc0e583c1040d00de3a382de804f002c00c800f04ee016c00380a7004e2f5c44c827b006e08c403f81c1008a027414340458ade02a415191dd080a042c9c8403780b609b411881c927fa0374043941103a244e2013c00b003237540078277004e15a49988bed0d2e046a013c0070016003c8c6805b014e08e406e851f04ee008c04893fe8033003c13b800b00b60c948dc800f000e0a1413e400f8016016c00380a7004e00dc17f8731060a09540f88057012619c402282b506c20b7c2f280f70136098c01186190cc20a7c2d885b502ea0ef4076801900fa077c3598089001e012c1ff806f06b9022619f80911cca05443898f1a80fb011c0748091022d01be003804706fa0b343c09148808b01048b0916705660964051803b048e059c1d8403b8a3614d44d59067231a02bc1aa4037806e009c005800700ae00ec0448045079e03a4177893c808b00ec0448047008a0c0408480bb231d01161e481f1231e085c1c3403b8bce002c02d8007014e0104037851b016e458403e8405008a021c0dd837504820a8c1d681f1032603241b9816d004a174401d40b78a3601042f3800b00b6001c05383cf03a228c40f8816d01260acc05190d923ba03740c987050e1a062a049c00b00d501be02085e70016016c00380a700ca459c19f8e35047607c46ea828704ca0a8c0498499091205b4012803b83c200ea01bc0270016016c0378057006e010419f81ad0586028201bc00700ca0bbc0058209011200dc93140898016001c0ef80b5037501be013800b000e015c0378089079e0bbc01b811a8113001c037800b011202d4045408983760c040238088816b0804177811a80df002c02d800700de0ce4003806f0376031c0f8808703be002c02d80a700d60acc05180b527de08b428d85e501ee260c71d810f02e902d615980a30baa010428d8ecd045a179407b8983004a040c057c15b21b208f2037c00b00b6001c053807d079e127424580c705de375426482b300de)) (q (ReplayFast.packedGroup 6 0x42041ed400f801e03b43908008801f06ec00583b1001e007400b81cd00d2050a00bc069028d005627284e7009200d4115400f801e00b43248009002203b40b991ef0045003e07680210b9606ec066800b00121acc008801509d6005c007886d08fe095c1f5845f08c2097c19084cd006e0e0c1208172801f008427585cb113a22ec37d830b001e00a200bc02109d6005c43688bb2739005e01084eb07da11fc4d683eb205247bc07f4015813a00240768011002a00842e5802b04be13940dd80e5002e037c085801f0042139400b81bb019a1acc1f68257135a117c0d184cd02f6156429e402b89ca11848278d9704ad005607680210b96002c0048011002a097c02484610032095c00fc86d113a00a200ac01f06420aac94080148017010c0058219014d00a60b985f123de08aa005c0430d4a002c020401f85560612005c2af03750026005802900ae002431f82af00b100260088031001213ac00f94710045007e018800b007206ec35980110056007c1798cd9023a32f200fc6cb001213ac6b986fb11863b1c2fc801e80730024275802900ae002c008864b055a0a84478802d153a0c0417f85f9048500c600580111b720014028869f0057359c3768dbe805309dc02080110cf236e200fc06904ce08aa005c023043200440058009003e00c46b38d251b7236ac37b88b91b660514642400b805621f407680110052139401c80cd0d6613947e885cb0402002c8f789ad00d20e7c09d80f5209e118473b86cb227a034c181876104f100e60088db2805300c407685cb005621f4465821904020334359801106c2029c014864923de00ec26781f501b201a44d6825f08c244f43ad8761007208d4967854d215d00ee1b081b5006e00ec9698056807709dc05082a709d635146978d4d19c620c46e1403184320092015cea10d660ed2012c0a70085007e10c801d8c9200c2008c3610e26007433880ed0ea6232c00f82af00b60334012801100760eec0214025801213ac35c83968023007400f82af00b619040728025229200443c09067136a008a012c025004603449064025803a007c157805b01ca021405f82b3013a1c4c1b0867101da1d4c4658ea106a20d1401186410e2607d418d802b0e5a011402f8eb10ad60874012803d02bd00ae04c808a803b007401d8159001600ac39a401d869e00743238031814e00a200ec0310026051c011834f003e004c1b080ed0062375404283510e26013400e8677136a1d4c02288cb1d423ac41eb404d81420132018c031069e016a018c73500b6001c015c02303de475200fc2310e260d8400f80d10045007e02b830b01da015c00486790ea61ae42758f6c802701a4079400980d20082002c04f0c620024148800500261bb4100801f197632dc0058cb5048a2024717826905da3292009c0b10311001600981490026002c004804f05221bb4100814100a6001401584270802202471782ed08ba332a015c0130282314a002c20100121bb402782910026002c0a080530c620bb40158c43189e00c40c4800504fd00ae31884010056203c3e1806f0106015464840538ce2315c66e8cdb1932065c0bc401380a619c4009806a80a7007c09e8cd4809f1a9403880090dda0804478801f00a634b464f8d2705da342c0278073198d013e09e804e80a70524027c0090dda23c402780530016019c1b5405380121bb4478801f00a5013e00486ed11e2007c0278053802634b2027c009040223c4005814100a60bb4633804f189a31846228c5900e700cc1608164809f19c4474804f191e330c1458cc4809f24943de87bf1c5e1f1c0b2804e80a71bb46948c651992328c019829d124a40cc0b2400991e234441008009003e32ac0298149188d014e0048201003e32ac0058ca9084e0a5c8dd80530282324a004c671001201cc0808013003101ce004863111e219c400588d718e20d646ae8197031100263188073016200240c4832b04ee19f414a809f049a3542039c01f199a04fc6af401f8dee007c16286a500e23572033c6710099007e00f80730de21bdc3178423000632bc1088d15099e019c33883eb036a028402b82ed065d01ce10086f70c5e108c6538003803e11dc01983ef1c32000a01ac321006901c6324802880df20e40c4406d8c924a04016818480d30c34011801f243d019635c801a80230044202406380220e4a030c0112345017e00883a480b700441be405980220ce2028c011029d012e0088136809300440884047802201ca022c01115c1010e008942680830044941403f802249da01dc01124dd00de0089138805b00448b5402980221b02013c011170500860088050803f13ac00d401d8022011c19a84050c9a398200dc0110405005e00889008027080404a401181c2004400b80230ba6006c2c780210026009c11b800700b60b7425284a3036a0ebc235803f038606b40be801d142a097200dc01f002e006c00c800705f603844ee80288037008c00d8027802e038401489dd002e004407082fb00d5006e07080170ba6128c2db82130022006c1e48021036a0f4402c820c80430044070802909e219dc6d6401b81c2005c252821b03b6021c02f85f7042600dc2f380290036228c01f80268037005c07085d30946119c2db80370022006c1c4806a802f00440708017093a056200bc02d00220384014804b0432) (ReplayFast.packedGroup 4 0x3b400d812f0036001427284eb099e008c003813d000201b41db80350c7e00b2000c01b01e6008c00284eb09ca001c05080570612000c1b183b1027a023404b803f0002034426a800903fa0984368802e800f006c0008023000a13ac272831b09aa002c00383bf00b9002e00180590c7e0a4a000c01b000a13ac001814300020864100800c800b0004079800f01c200140088d5f00d60c34184863f008601643528057054a002a008c219004a01aa002c0e1001e00b434f863f1b5a0734009800502860142006c00d00860a4a005cdb11a92369465b8d3d016600cc0d487c501ad0026079802300d2085a001c00301da0006032800080070044001800b001203b439083b103c6015c33c83091ac1004600480ed02e60054001804b0d46001c325800901da004400b834d0e420ec200bd1ef005a14f42ac824100c6018408584cc802b000c325802d001601aa001c0030d96006400480ed0022008c38f91ef020d003e324802d0031000e00580090d6603b4008800f040201643168649003a004c0028015002e007c00184ed008e47bc38f8026800706d40508057061232b40018d6a803f13940da80a100ae0c2465684771ad5005601080151b590076076800f0026133c3598005002f1be400d88bb1d42))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28555 : (runProg 6 (evenMask 217) (s28555,get4 s28555 0) p28555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h56 h60 h64 h78 h80 h87 h88 h91 h94 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28555 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z749 u16 16),Z4876,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1778,(R (R (R Z6458 u30 30) u88 88) u94 94),Z1778,Z1778⟩,(R u49 Z2493 49)⟩,⟨⟨Z162,Z3684,Z162,Z162⟩,⟨Z994,(R Z5117 u78 78),Z994,Z994⟩,⟨Z1967,(R (R Z6851 u30 30) u94 94),Z1967,Z1967⟩,Z2670⟩,⟨⟨(R Z323 u23 23),Z4012,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5377,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2086,Z7278,Z2086,Z2086⟩,(R u49 Z2902 49)⟩,⟨⟨Z501,(R (R Z4488 u27 27) u91 91),Z501,Z501⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R Z5680 u27 27) u91 91),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7703 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u80 Z823 80),(R Z4957 u22 22),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1841,(R (R Z6582 u30 30) u94 94),Z1841,Z1841⟩,(R u113 Z2516 113)⟩,⟨⟨Z186,Z3761,Z186,Z186⟩,⟨Z1017,(R Z5167 u78 78),Z1017,Z1017⟩,⟨Z1990,Z6941,Z1990,Z1990⟩,(R u113 Z2712 113)⟩,⟨⟨Z359,Z4100,Z359,Z359⟩,⟨(R Z1301 u91 91),(R (R (R Z5453 u22 22) u27 27) u91 91),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7456 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u107 Z551 107),Z4600,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1515 u94 94),Z5769,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2314 109),(R (R Z7773 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z904 u22 22),(R (R Z4996 u27 27) u91 91),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1875,Z6694,Z1875,Z1875⟩,(R u113 Z2550 113)⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1063 u22 22) u23 23),Z5240,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2032,Z7025,Z2032,Z2032⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R u80 Z388 80),Z4220,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1333 u30 30),Z5602,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2212 43),(R (R Z7535 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z599,(R Z4761 u78 78),Z599,Z599⟩,⟨Z1608,Z6085,Z1608,Z1608⟩,⟨(R u45 Z2332 45),Z7818,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z933,Z5042,Z933,Z933⟩,⟨(R u45 Z1892 45),Z6786,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2604 113)⟩,⟨⟨Z277,Z3877,Z277,Z277⟩,⟨(R Z1144 u88 88),Z5271,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2058,Z7160,Z2058,Z2058⟩,(R u87 Z2833 87)⟩,⟨⟨Z459,(R (R Z4424 u27 27) u91 91),Z459,Z459⟩,⟨Z1413,(R (R Z5655 u27 27) u91 91),Z1413,Z1413⟩,⟨(R u107 Z2233 107),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u109 Z657 109),(R (R Z4839 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6322,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u109 (R u107 Z2409 107) 109),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z755 80),(R Z4911 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1782,(R (R Z6498 u30 30) u94 94),Z1782,Z1782⟩,(R u49 Z2499 49)⟩,⟨⟨Z172,Z3710,Z172,Z172⟩,⟨Z998,(R (R (R Z5130 u27 27) u78 78) u91 91),Z998,Z998⟩,⟨Z1975,Z6874,Z1975,Z1975⟩,(R Z2678 u124 124)⟩,⟨⟨(R u87 Z334 87),Z4048,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u56 Z1219 56),(R Z5410 u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2096 u120 120),(R (R Z7402 u30 30) u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z508 u78 78),(R (R Z4492 u27 27) u91 91),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1483,(R (R Z5687 u27 27) u91 91),Z1483,Z1483⟩,⟨(R u107 Z2270 107),(R (R Z7736 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u128 Z3238 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u80 (R Z827 u78 78) 80),Z4980,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1856,(R (R Z6594 u30 30) u94 94),Z1856,Z1856⟩,(R u113 Z2520 113)⟩,⟨⟨Z190,Z3765,Z190,Z190⟩,⟨Z1024,(R Z5178 u78 78),Z1024,Z1024⟩,⟨Z1994,(R Z6975 u88 88),Z1994,Z1994⟩,(R u113 Z2719 113)⟩,⟨⟨Z366,(R Z4124 u78 78),Z366,Z366⟩,⟨(R Z1306 u91 91),(R (R Z5588 u27 27) u91 91),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2177,Z7471,Z2177,Z2177⟩,Z2964⟩,⟨⟨Z568,Z4628,Z568,Z568⟩,⟨Z1572,Z5789,Z1572,Z1572⟩,⟨(R u109 Z2319 109),(R (R Z7778 u30 30) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3608,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z908 u22 22),Z5003,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1879,(R (R Z6722 u30 30) u94 94),Z1879,Z1879⟩,(R u113 Z2554 113)⟩,⟨⟨(R u65 Z239 65),Z3858,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1071 87),(R (R Z5248 u27 27) u91 91),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2046,Z7079,Z2046,Z2046⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R u80 Z397 80),(R (R Z4268 u27 27) u91 91),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1342,Z5610,Z1342,Z1342⟩,⟨(R u43 Z2217 43),(R (R Z7599 u30 30) u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨Z605,Z4773,Z605,Z605⟩,⟨(R u87 Z1618 87),(R (R Z6134 u30 30) u94 94),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2336 45),Z7838,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R Z5066 u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u109 Z1924 109),Z6796,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2614 113)⟩,⟨⟨Z289,Z3881,Z289,Z289⟩,⟨(R u87 Z1185 87),(R Z5350 u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2064,Z7225,Z2064,Z2064⟩,(R u56 Z2844 56)⟩,⟨⟨Z471,(R Z4464 u126 126),Z471,Z471⟩,⟨(R u60 Z1428 60),(R (R (R Z5661 u27 27) u91 91) u126 126),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u107 Z2238 107),(R Z7667 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u109 Z664 109),(R (R Z4843 u27 27) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6334,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2435,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 Z809 80),Z4924,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u43 Z1802 43),Z6538,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2508 113)⟩,⟨⟨Z176,Z3716,Z176,Z176⟩,⟨Z1002,(R (R (R (R Z5136 u27 27) u78 78) u91 91) u126 126),Z1002,Z1002⟩,⟨Z1981,Z6887,Z1981,Z1981⟩,(R u49 Z2682 49)⟩,⟨⟨(R u87 Z343 87),Z4069,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1254,(R (R (R Z5443 u22 22) u27 27) u91 91),Z1254,Z1254⟩,⟨Z2102,(R (R (R Z7425 u30 30) u88 88) u94 94),Z2102,Z2102⟩,Z2942⟩,⟨⟨(R u43 Z516 43),(R (R (R Z4507 u27 27) u91 91) u126 126),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1491 u30 30),(R (R Z5697 u27 27) u91 91),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2277 107),Z7754,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3555,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4985,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1862,Z6618,Z1862,Z1862⟩,(R u49 Z2526 49)⟩,⟨⟨(R u1 Z195 1),Z3773,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1031,(R (R Z5196 u27 27) u91 91),Z1031,Z1031⟩,⟨Z2006,(R (R Z6992 u30 30) u94 94),Z2006,Z2006⟩,Z2731⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4144 u27 27) u78 78) u91 91),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1311,(R (R Z5592 u27 27) u91 91),Z1311,Z1311⟩,⟨Z2198,(R Z7502 u88 88),Z2198,Z2198⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R Z587 u16 16),(R Z4688 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1588,Z5970,Z1588,Z1588⟩,⟨(R u109 Z2323 109),(R (R Z7784 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3324⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨Z923,Z5014,Z923,Z923⟩,⟨Z1883,(R Z6736 u88 88),Z1883,Z1883⟩,(R u113 Z2558 113)⟩,⟨⟨Z258,Z3862,Z258,Z258⟩,⟨(R u87 Z1082 87),(R (R Z5252 u27 27) u91 91),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2050,(R (R Z7128 u30 30) u94 94),Z2050,Z2050⟩,(R u56 Z2795 56)⟩,⟨⟨Z429,(R (R (R Z4321 u22 22) u27 27) u91 91),Z429,Z429⟩,⟨Z1349,Z5624,Z1349,Z1349⟩,⟨(R u43 Z2224 43),(R (R (R Z7643 u30 30) u88 88) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z611,Z4789,Z611,Z611⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z6198 u30 30) u94 94),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u109 Z2356 109),Z3388⟩⟩,⟨⟨⟨Z149,Z3671,Z149,Z149⟩,⟨(R u87 Z969 87),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1943,(R (R (R Z6820 u30 30) u88 88) u94 94),Z1943,Z1943⟩,Z2628⟩,⟨⟨(R Z297 u78 78),Z3885,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1189 87),(R (R Z5355 u27 27) u91 91),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u56 Z2068 56),(R (R Z7248 u30 30) u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u56 Z2852 56)⟩,⟨⟨Z478,(R (R Z4472 u27 27) u91 91),Z478,Z478⟩,⟨(R u60 Z1432 60),(R (R Z5665 u27 27) u91 91),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2242,(R Z7675 u88 88),Z2242,Z2242⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z693 u16 16),Z4849,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1755,Z6362,Z1755,Z1755⟩,(R (R Z2459 u16 16) u64 64),Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3503,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u80 Z813 80),Z4930,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u107 Z1819 107),(R (R Z6574 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2512 113)⟩,⟨⟨Z181,Z3756,Z181,Z181⟩,⟨Z1006,(R Z5149 u78 78),Z1006,Z1006⟩,⟨Z1986,Z6898,Z1986,Z1986⟩,(R u49 Z2694 49)⟩,⟨⟨Z353,(R (R Z4075 u27 27) u91 91),Z353,Z353⟩,⟨Z1286,(R (R (R Z5447 u22 22) u27 27) u91 91),Z1286,Z1286⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7444 u30 30) u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2952⟩,⟨⟨(R u43 Z530 43),(R (R Z4512 u27 27) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1509,Z5710,Z1509,Z1509⟩,⟨(R u45 Z2309 45),Z7761,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3561,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4992 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1867,Z6662,Z1867,Z1867⟩,(R u49 Z2530 49)⟩,⟨⟨(R u1 Z207 1),Z3826,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1038 u88 88),Z5236,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2020,(R (R Z7005 u30 30) u94 94),Z2020,Z2020⟩,(R u56 Z2748 56)⟩,⟨⟨(R u80 Z381 80),(R (R Z4184 u78 78) u126 126),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1321,Z5598,Z1321,Z1321⟩,⟨Z2203,(R (R Z7522 u30 30) u94 94),Z2203,Z2203⟩,(R Z2997 u126 126)⟩,⟨⟨(R u80 Z592 80),(R (R Z4739 u27 27) u91 91),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1601,(R (R Z5994 u30 30) u94 94),Z1601,Z1601⟩,⟨(R u109 Z2327 109),(R (R Z7789 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z928,Z5024,Z928,Z928⟩,⟨Z1887,Z6779,Z1887,Z1887⟩,(R u49 Z2579 49)⟩,⟨⟨(R Z270 u22 22),Z3873,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1131,Z5258,Z1131,Z1131⟩,⟨Z2054,(R (R Z7143 u30 30) u94 94),Z2054,Z2054⟩,(R u87 Z2829 87)⟩,⟨⟨(R u65 Z443 65),(R Z4348 u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1356 u94 94),Z5642,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2228 107),(R Z7650 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u45 Z625 45),Z4829,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u80 Z1657 80),(R Z6304 u88 88),(R u80 Z1657 80),(R u80 Z1657 80)⟩,(R u45 (R u43 Z2383 43) 45),Z3399⟩⟩,⟨⟨⟨Z158,Z3677,Z158,Z158⟩,⟨Z990,(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),Z990,Z990⟩,⟨Z1962,(R (R Z6839 u30 30) u94 94),Z1962,Z1962⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨Z309,(R (R Z4001 u27 27) u91 91),Z309,Z309⟩,⟨(R u87 Z1193 87),(R (R (R Z5361 u27 27) u91 91) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2079,(R (R Z7261 u30 30) u94 94),Z2079,Z2079⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z489,(R (R Z4476 u27 27) u91 91),Z489,Z489⟩,⟨Z1451,(R (R Z5671 u27 27) u91 91),Z1451,Z1451⟩,⟨(R u43 Z2246 43),(R (R Z7688 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3183 u30 30)⟩,⟨⟨Z724,Z4867,Z724,Z724⟩,⟨Z1771,Z6384,Z1771,Z1771⟩,(R u128 (R u80 Z2481 80) 128),Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z751 80),(R Z4881 u126 126),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1779,(R Z6470 u88 88),Z1779,Z1779⟩,(R u49 Z2495 49)⟩,⟨⟨Z164,Z3686,Z164,Z164⟩,⟨Z995,(R (R (R Z5127 u27 27) u78 78) u91 91),Z995,Z995⟩,⟨Z1969,(R (R Z6852 u30 30) u94 94),Z1969,Z1969⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u87 Z329 87),Z4016,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5380 u126 126),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2088,Z7280,Z2088,Z2088⟩,Z2916⟩,⟨⟨Z505,(R (R Z4489 u27 27) u91 91),Z505,Z505⟩,⟨(R Z1465 u124 124),(R (R Z5681 u27 27) u91 91),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u43 Z2251 43),(R (R Z7733 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3522,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u80 (R Z824 u78 78) 80),(R Z4958 u22 22),(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨Z1849,(R (R Z6586 u30 30) u94 94),Z1849,Z1849⟩,(R u113 Z2517 113)⟩,⟨⟨Z187,Z3762,Z187,Z187⟩,⟨Z1018,(R Z5172 u78 78),Z1018,Z1018⟩,⟨Z1991,Z6943,Z1991,Z1991⟩,(R u113 Z2713 113)⟩,⟨⟨Z360,Z4104,Z360,Z360⟩,⟨(R Z1302 u91 91),(R Z5473 u22 22),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2155,(R (R Z7457 u30 30) u94 94),Z2155,Z2155⟩,(R u60 Z2960 60)⟩,⟨⟨(R u107 Z556 107),Z4604,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1516 u94 94),(R Z5772 u126 126),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2315 109),(R (R Z7774 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z905 u22 22),(R (R Z4997 u27 27) u91 91),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1876,Z6713,Z1876,Z1876⟩,(R u113 Z2551 113)⟩,⟨⟨(R u65 Z231 65),Z3831,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5245 u126 126),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2041,Z7068,Z2041,Z2041⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R u80 Z390 80),Z4232,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1335,Z5603,Z1335,Z1335⟩,⟨(R u43 Z2213 43),Z7552,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨(R u80 Z602 80),(R Z4763 u78 78),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u87 Z1612 87),Z6110,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2333 45),Z7821,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z934,(R Z5049 u126 126),Z934,Z934⟩,⟨(R u45 Z1905 45),Z6788,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u113 Z2605 113)⟩,⟨⟨Z283,Z3878,Z283,Z283⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5301 u126 126),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u56 Z2059 56),Z7161,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R Z2834 u120 120)⟩,⟨⟨Z460,Z4426,Z460,Z460⟩,⟨Z1424,(R (R Z5656 u27 27) u91 91),Z1424,Z1424⟩,⟨(R u107 Z2234 107),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u109 Z659 109),(R (R Z4840 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6326,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u109 (R u107 Z2419 107) 109),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z758 80),(R Z4914 u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1784,Z6518,Z1784,Z1784⟩,(R u49 Z2505 49)⟩,⟨⟨Z173,Z3712,Z173,Z173⟩,⟨Z999,(R (R (R Z5131 u27 27) u78 78) u91 91),Z999,Z999⟩,⟨Z1976,Z6875,Z1976,Z1976⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨(R u87 Z336 87),(R Z4052 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u56 Z1220 56),(R (R (R Z5431 u22 22) u27 27) u91 91),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z2099 u120 120),Z7405,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u113 Z2930 113)⟩,⟨⟨(R Z510 u78 78),(R (R Z4496 u27 27) u91 91),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1484,(R (R (R Z5691 u27 27) u91 91) u126 126),Z1484,Z1484⟩,⟨(R u107 Z2272 107),(R (R Z7737 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u80 Z828 80),Z4982,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1858,(R (R Z6595 u30 30) u94 94),Z1858,Z1858⟩,(R u113 Z2521 113)⟩,⟨⟨Z191,Z3767,Z191,Z191⟩,⟨Z1025,(R Z5182 u78 78),Z1025,Z1025⟩,⟨Z1995,(R Z6976 u88 88),Z1995,Z1995⟩,(R u113 Z2720 113)⟩,⟨⟨Z369,(R (R (R Z4141 u27 27) u78 78) u91 91),Z369,Z369⟩,⟨Z1307,(R (R Z5589 u27 27) u91 91),Z1307,Z1307⟩,⟨Z2178,Z7474,Z2178,Z2178⟩,Z2965⟩,⟨⟨Z573,(R Z4644 u126 126),Z573,Z573⟩,⟨Z1575,(R Z5855 u126 126),Z1575,Z1575⟩,⟨(R u109 Z2320 109),(R (R Z7780 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3609,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z920,Z5004,Z920,Z920⟩,⟨Z1880,Z6724,Z1880,Z1880⟩,(R u113 Z2555 113)⟩,⟨⟨Z244,Z3859,Z244,Z244⟩,⟨(R u87 Z1072 87),(R (R Z5249 u27 27) u91 91),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2047,Z7088,Z2047,Z2047⟩,Z2787⟩,⟨⟨(R Z402 u88 88),Z4284,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1343,Z5611,Z1343,Z1343⟩,⟨(R u43 Z2218 43),(R (R Z7601 u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u80 Z608 80),Z4774,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1621 u91 91),Z6174,(R Z1621 u91 91),(R Z1621 u91 91)⟩,(R u45 Z2337 45),Z3378⟩⟩,⟨⟨⟨Z139,Z3658,Z139,Z139⟩,⟨(R Z959 u23 23),(R Z5067 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1925 109),(R (R Z6797 u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2616 113)⟩,⟨⟨Z292,Z3882,Z292,Z292⟩,⟨(R u87 Z1186 87),(R (R Z5352 u27 27) u91 91),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u56 Z2065 56),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u56 Z2846 56)⟩,⟨⟨Z472,(R (R Z4469 u27 27) u91 91),Z472,Z472⟩,⟨(R u60 Z1429 60),(R (R Z5662 u27 27) u91 91),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2239 107),(R Z7668 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z665 u78 78),(R (R Z4844 u27 27) u91 91),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1731,Z6338,Z1731,Z1731⟩,(R Z2456 u64 64),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z810 80),(R (R Z4925 u27 27) u91 91),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u43 Z1804 43),Z6554,(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R u113 Z2509 113)⟩,⟨⟨Z177,Z3733,Z177,Z177⟩,⟨Z1003,(R (R (R Z5137 u27 27) u78 78) u91 91),Z1003,Z1003⟩,⟨Z1982,(R Z6889 u88 88),Z1982,Z1982⟩,(R u49 Z2687 49)⟩,⟨⟨(R u87 Z345 87),Z4071,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1275 u27 27),(R (R (R Z5444 u22 22) u27 27) u91 91),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7429 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2946⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4508 u27 27) u91 91) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1503,(R (R (R Z5700 u27 27) u91 91) u126 126),Z1503,Z1503⟩,⟨(R u45 Z2299 45),Z7755,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3557,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4986,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1863,Z6638,Z1863,Z1863⟩,(R u49 Z2527 49)⟩,⟨⟨(R u1 Z200 1),Z3774,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1035,Z5198,Z1035,Z1035⟩,⟨Z2012,Z6995,Z2012,Z2012⟩,Z2734⟩,⟨⟨(R Z378 u16 16),(R Z4156 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1315,(R (R Z5593 u27 27) u91 91),Z1315,Z1315⟩,⟨Z2199,(R (R (R Z7503 u30 30) u88 88) u94 94),Z2199,Z2199⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R Z588 u16 16),(R Z4704 u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1593 u23 23) u27 27),Z5974,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2324 109),(R (R Z7785 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z924,Z5015,Z924,Z924⟩,⟨Z1884,(R (R Z6739 u30 30) u94 94),Z1884,Z1884⟩,Z2574⟩,⟨⟨Z262,Z3863,Z262,Z262⟩,⟨(R u87 Z1083 87),(R (R Z5253 u27 27) u91 91),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2051,Z7131,Z2051,Z2051⟩,Z2801⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4322 u22 22) u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z5631,Z1353,Z1353⟩,⟨(R u43 Z2225 43),(R Z7646 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z615,(R (R (R Z4801 u22 22) u27 27) u91 91),Z615,Z615⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6218,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u109 Z2357 109),Z3392⟩⟩,⟨⟨⟨Z150,Z3672,Z150,Z150⟩,⟨(R u87 Z981 87),(R Z5078 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1950,(R Z6822 u88 88),Z1950,Z1950⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨(R Z298 u78 78),Z3886,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1190 87),(R (R Z5356 u27 27) u91 91),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u56 Z2069 56),Z7255,(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u56 Z2853 56)⟩,⟨⟨Z480,(R (R Z4473 u27 27) u91 91),Z480,Z480⟩,⟨(R u60 Z1433 60),(R (R Z5666 u27 27) u91 91),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u43 Z2243 43),(R Z7676 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4858,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1756,(R (R Z6366 u30 30) u94 94),Z1756,Z1756⟩,(R (R Z2460 u16 16) u64 64),Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3505,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u80 Z820 80),(R (R Z4940 u27 27) u91 91),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u107 Z1828 107),(R (R Z6577 u30 30) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2513 113)⟩,⟨⟨Z182,Z3758,Z182,Z182⟩,⟨Z1007,(R Z5150 u78 78),Z1007,Z1007⟩,⟨Z1987,Z6932,Z1987,Z1987⟩,(R u49 Z2699 49)⟩,⟨⟨Z354,(R (R Z4076 u27 27) u91 91),Z354,Z354⟩,⟨Z1287,(R (R (R Z5448 u22 22) u27 27) u91 91),Z1287,Z1287⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7448,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2953⟩,⟨⟨(R u107 Z542 107),Z4568,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1510,Z5738,Z1510,Z1510⟩,⟨(R u45 Z2310 45),(R (R Z7770 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4993 u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1869,Z6666,Z1869,Z1869⟩,(R u49 Z2531 49)⟩,⟨⟨(R u65 Z221 65),Z3827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1040 u88 88),Z5237,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2021,(R (R Z7006 u30 30) u94 94),Z2021,Z2021⟩,(R Z2759 u22 22)⟩,⟨⟨Z383,(R Z4188 u78 78),Z383,Z383⟩,⟨Z1322,Z5599,Z1322,Z1322⟩,⟨Z2204,Z7526,Z2204,Z2204⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z593,(R Z4749 u126 126),Z593,Z593⟩,⟨Z1602,Z6014,Z1602,Z1602⟩,⟨(R u109 Z2328 109),(R (R Z7791 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z929,Z5031,Z929,Z929⟩,⟨Z1888,(R Z6781 u88 88),Z1888,Z1888⟩,(R u49 Z2588 49)⟩,⟨⟨(R Z271 u22 22),Z3874,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1140,Z5263,Z1140,Z1140⟩,⟨(R u56 Z2055 56),Z7152,(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2830⟩,⟨⟨(R u65 Z446 65),(R (R Z4364 u22 22) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,(R Z5645 u126 126),Z1357,Z1357⟩,⟨(R u107 Z2229 107),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3105⟩,⟨⟨(R u45 Z627 45),Z4830,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u128 (R u80 Z1661 80) 128),Z6306,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,(R u45 (R u43 Z2393 43) 45),Z3403⟩⟩,⟨⟨⟨Z159,Z3680,Z159,Z159⟩,⟨Z991,(R (R Z5096 u22 22) u78 78),Z991,Z991⟩,⟨Z1964,Z6843,Z1964,Z1964⟩,(R u56 Z2647 56)⟩,⟨⟨Z315,(R (R Z4002 u27 27) u91 91),Z315,Z315⟩,⟨(R u87 Z1194 87),(R (R Z5362 u27 27) u91 91),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2080,(R (R Z7263 u30 30) u94 94),Z2080,Z2080⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z495,(R (R Z4480 u27 27) u91 91),Z495,Z495⟩,⟨Z1453,(R (R Z5674 u27 27) u91 91),Z1453,Z1453⟩,⟨(R u43 Z2247 43),(R (R Z7697 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z746 u16 16),Z4868,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1772,Z6386,Z1772,Z1772⟩,(R u49 Z2490 49),Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u80 Z752 80),(R Z4892 u126 126),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1780,(R Z6476 u88 88),Z1780,Z1780⟩,(R u49 Z2496 49)⟩,⟨⟨Z166,Z3707,Z166,Z166⟩,⟨Z996,(R (R (R Z5128 u27 27) u78 78) u91 91),Z996,Z996⟩,⟨Z1970,(R (R Z6854 u30 30) u94 94),Z1970,Z1970⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R u87 Z332 87),Z4020,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5381,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2090,(R Z7399 u88 88),Z2090,Z2090⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z506 u78 78),(R (R Z4490 u27 27) u91 91),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1466,(R (R Z5682 u27 27) u91 91),Z1466,Z1466⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7734 u30 30) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u80 (R Z825 u78 78) 80),(R Z4960 u22 22),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1850,(R (R Z6588 u30 30) u94 94),Z1850,Z1850⟩,(R u113 Z2518 113)⟩,⟨⟨Z188,Z3763,Z188,Z188⟩,⟨Z1019,(R Z5173 u78 78),Z1019,Z1019⟩,⟨Z1992,(R (R Z6950 u30 30) u94 94),Z1992,Z1992⟩,(R u113 Z2714 113)⟩,⟨⟨Z363,(R Z4116 u126 126),Z363,Z363⟩,⟨(R Z1304 u91 91),(R Z5482 u22 22),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2175,(R (R Z7459 u30 30) u94 94),Z2175,Z2175⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z559 u91 91),(R Z4616 u126 126),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R Z1517 u94 94),Z5774,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2316 109),(R (R Z7776 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z906 u22 22),(R (R (R Z5000 u27 27) u91 91) u126 126),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1877,Z6716,Z1877,Z1877⟩,(R u113 Z2552 113)⟩,⟨⟨(R u65 Z232 65),Z3833,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5246,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2043,Z7075,Z2043,Z2043⟩,(R Z2783 u120 120)⟩,⟨⟨Z392,(R (R Z4265 u27 27) u91 91),Z392,Z392⟩,⟨Z1337,(R Z5606 u126 126),Z1337,Z1337⟩,⟨(R u43 Z2214 43),Z7555,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u80 Z603 80),Z4771,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u87 Z1613 87),Z6114,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2334 45),Z7833,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3653,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,(R (R (R Z5061 u27 27) u78 78) u91 91),Z936,Z936⟩,⟨Z1913,Z6790,Z1913,Z1913⟩,(R u113 Z2612 113)⟩,⟨⟨Z285,Z3879,Z285,Z285⟩,⟨(R Z1146 u94 94),(R (R (R Z5315 u22 22) u27 27) u91 91),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u56 Z2061 56),Z7164,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u56 Z2841 56)⟩,⟨⟨Z466,Z4440,Z466,Z466⟩,⟨Z1425,(R (R Z5657 u27 27) u91 91),Z1425,Z1425⟩,⟨(R u107 Z2235 107),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 Z660 109),(R (R Z4841 u27 27) u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6328,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u109 (R u107 Z2420 107) 109),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z776,(R Z4915 u78 78),Z776,Z776⟩,⟨(R u43 Z1789 43),Z6522,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2506 113)⟩,⟨⟨Z174,Z3713,Z174,Z174⟩,⟨Z1000,(R (R (R Z5132 u27 27) u78 78) u91 91),Z1000,Z1000⟩,⟨Z1979,Z6876,Z1979,Z1979⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R u87 Z340 87),(R Z4061 u22 22),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u56 Z1221 56),(R Z5434 u22 22),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z2100 u120 120),Z7406,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z511 u78 78),(R (R (R Z4505 u27 27) u91 91) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1489 u30 30),(R (R Z5693 u27 27) u91 91),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2273 107),(R (R Z7738 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u80 (R Z829 u78 78) 80),Z4983,(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1859,Z6606,Z1859,Z1859⟩,Z2522⟩,⟨⟨Z192,Z3769,Z192,Z192⟩,⟨Z1029,(R Z5186 u78 78),Z1029,Z1029⟩,⟨Z1996,(R Z6977 u88 88),Z1996,Z1996⟩,(R u113 Z2725 113)⟩,⟨⟨Z372,(R (R (R Z4142 u27 27) u78 78) u91 91),Z372,Z372⟩,⟨Z1309,(R (R Z5590 u27 27) u91 91),Z1309,Z1309⟩,⟨Z2195,Z7476,Z2195,Z2195⟩,Z2982⟩,⟨⟨Z579,Z4648,Z579,Z579⟩,⟨Z1576,Z5895,Z1576,Z1576⟩,⟨(R u109 Z2321 109),(R (R Z7782 u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z921,Z5005,Z921,Z921⟩,⟨Z1881,Z6733,Z1881,Z1881⟩,(R u113 Z2556 113)⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨Z1076,(R (R Z5250 u27 27) u91 91),Z1076,Z1076⟩,⟨Z2048,(R (R (R Z7109 u30 30) u88 88) u94 94),Z2048,Z2048⟩,(R u56 Z2790 56)⟩,⟨⟨Z406,Z4292,Z406,Z406⟩,⟨Z1347,(R Z5615 u126 126),Z1347,Z1347⟩,⟨(R u43 Z2222 43),Z7621,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u80 Z609 80),Z4783,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1625,Z6178,Z1625,Z1625⟩,(R u45 Z2338 45),Z3384⟩⟩,⟨⟨⟨Z141,Z3665,Z141,Z141⟩,⟨(R Z960 u27 27),(R Z5068 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z1931 109),Z6801,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z294 u78 78),Z3883,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1187 87),(R (R Z5353 u27 27) u91 91),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u56 Z2066 56),(R (R Z7239 u30 30) u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u56 Z2847 56)⟩,⟨⟨Z475,(R (R Z4470 u27 27) u91 91),Z475,Z475⟩,⟨Z1430,(R (R Z5663 u27 27) u91 91),Z1430,Z1430⟩,⟨(R u107 Z2240 107),(R Z7673 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z689,(R (R (R Z4847 u27 27) u91 91) u126 126),Z689,Z689⟩,⟨Z1742,(R Z6356 u88 88),Z1742,Z1742⟩,(R Z2457 u16 16),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u80 Z811 80),Z4926,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u107 Z1815 107),Z6558,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2510 113)⟩,⟨⟨Z179,Z3735,Z179,Z179⟩,⟨Z1004,(R Z5138 u78 78),Z1004,Z1004⟩,⟨Z1984,(R (R Z6892 u30 30) u94 94),Z1984,Z1984⟩,(R u49 Z2688 49)⟩,⟨⟨(R u87 Z346 87),(R (R Z4073 u27 27) u91 91),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1276 u27 27),(R (R (R Z5445 u22 22) u27 27) u91 91),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z7430 u88 88),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u60 Z2947 60)⟩,⟨⟨(R u43 Z521 43),(R (R Z4509 u27 27) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1506,(R (R Z5701 u27 27) u91 91),Z1506,Z1506⟩,⟨(R u45 Z2300 45),Z7757,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3250⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3559,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4989 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1864,Z6654,Z1864,Z1864⟩,(R u49 Z2528 49)⟩,⟨⟨(R u1 Z201 1),Z3813,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1036 u88 88),(R (R (R Z5210 u22 22) u27 27) u91 91),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2017,(R (R Z7002 u30 30) u94 94),Z2017,Z2017⟩,(R u56 Z2736 56)⟩,⟨⟨(R Z379 u16 16),(R Z4166 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1316,(R (R (R Z5596 u27 27) u91 91) u126 126),Z1316,Z1316⟩,⟨Z2201,(R Z7507 u88 88),Z2201,Z2201⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R Z590 u16 16),(R Z4732 u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1594 u23 23) u27 27),Z5986,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 Z2325 109),(R (R Z7787 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z926,Z5016,Z926,Z926⟩,⟨Z1885,Z6742,Z1885,Z1885⟩,Z2575⟩,⟨⟨Z265,Z3866,Z265,Z265⟩,⟨Z1127,(R (R (R Z5256 u27 27) u91 91) u126 126),Z1127,Z1127⟩,⟨(R u56 Z2052 56),(R (R Z7139 u30 30) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z2827⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4324 u22 22) u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1354 u94 94),(R Z5636 u126 126),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2226 107),(R Z7647 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z618,(R (R Z4826 u27 27) u91 91),Z618,Z618⟩,⟨(R (R Z1650 u16 16) u64 64),Z6294,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u109 Z2360 109),Z3394⟩⟩,⟨⟨⟨Z152,Z3674,Z152,Z152⟩,⟨(R Z986 u91 91),(R Z5080 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1955,(R Z6823 u88 88),Z1955,Z1955⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨(R Z299 u78 78),(R (R Z3926 u27 27) u91 91),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1191 87),(R (R Z5357 u27 27) u91 91),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2076,(R (R Z7257 u30 30) u94 94),Z2076,Z2076⟩,(R u56 Z2856 56)⟩,⟨⟨Z483,(R (R Z4474 u27 27) u91 91),Z483,Z483⟩,⟨(R Z1434 u27 27),(R (R Z5667 u27 27) u91 91),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u43 Z2244 43),(R Z7680 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4861,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1768,Z6370,Z1768,Z1768⟩,(R u128 (R u80 Z2477 80) 128),Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3517,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u80 Z821 80),Z4947,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1833,(R (R Z6578 u30 30) u94 94),Z1833,Z1833⟩,(R u113 Z2514 113)⟩,⟨⟨Z183,Z3759,Z183,Z183⟩,⟨Z1008,(R Z5151 u78 78),Z1008,Z1008⟩,⟨Z1988,Z6939,Z1988,Z1988⟩,(R u49 Z2700 49)⟩,⟨⟨Z356,Z4088,Z356,Z356⟩,⟨Z1290,(R (R (R Z5449 u22 22) u27 27) u91 91),Z1290,Z1290⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7453 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u60 Z2957 60)⟩,⟨⟨(R u107 Z545 107),(R Z4584 u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1513 u94 94),Z5763,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2311 45),(R (R Z7771 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3570,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4994 u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1873,Z6682,Z1873,Z1873⟩,(R u49 Z2532 49)⟩,⟨⟨(R u65 Z225 65),Z3828,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1041 u88 88),Z5238,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2022,(R (R Z7007 u30 30) u94 94),Z2022,Z2022⟩,Z2770⟩,⟨⟨(R u80 Z384 80),(R (R Z4206 u27 27) u91 91),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1323,Z5600,Z1323,Z1323⟩,⟨Z2205,(R (R Z7533 u30 30) u94 94),Z2205,Z2205⟩,Z2999⟩,⟨⟨(R u80 Z596 80),(R Z4752 u78 78),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u87 Z1606 87),Z6018,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2330 45),(R (R Z7792 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z930,(R Z5034 u126 126),Z930,Z930⟩,⟨Z1889,Z6783,Z1889,Z1889⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z273 u22 22),Z3875,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5267,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2056,Z7155,Z2056,Z2056⟩,(R u87 Z2831 87)⟩,⟨⟨(R u65 Z449 65),(R Z4367 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1358 u94 94),(R (R Z5653 u27 27) u91 91),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2230 107),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u45 Z628 45),(R Z4836 u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u128 (R u80 Z1670 80) 128),(R (R Z6314 u30 30) u94 94),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,(R u45 (R u43 Z2394 43) 45),Z3405⟩⟩,⟨⟨⟨Z160,Z3682,Z160,Z160⟩,⟨Z992,(R (R (R Z5115 u27 27) u78 78) u91 91),Z992,Z992⟩,⟨Z1965,(R (R Z6849 u30 30) u94 94),Z1965,Z1965⟩,(R u60 Z2648 60)⟩,⟨⟨Z318,(R (R Z4003 u27 27) u91 91),Z318,Z318⟩,⟨(R (R u87 Z1195 87) u88 88),Z5363,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2082,Z7270,Z2082,Z2082⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z499,(R (R Z4482 u27 27) u91 91),Z499,Z499⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z5675 u27 27) u91 91),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7699 u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3211⟩,⟨⟨(R Z747 u16 16),Z4869,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1774,Z6390,Z1774,Z1774⟩,(R u49 Z2491 49),Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3467,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z753 80),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1781,(R Z6486 u88 88),Z1781,Z1781⟩,(R u49 Z2497 49)⟩,⟨⟨Z167,Z3708,Z167,Z167⟩,⟨Z997,(R (R (R Z5129 u27 27) u78 78) u91 91),Z997,Z997⟩,⟨Z1973,Z6872,Z1973,Z1973⟩,(R Z2677 u120 120)⟩,⟨⟨Z333,(R Z4044 u126 126),Z333,Z333⟩,⟨Z1218,Z5391,Z1218,Z1218⟩,⟨Z2093,Z7401,Z2093,Z2093⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z507 u78 78),(R (R Z4491 u27 27) u91 91),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1477,(R (R (R Z5685 u27 27) u91 91) u126 126),Z1477,Z1477⟩,⟨(R u107 Z2269 107),(R (R Z7735 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3525,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u80 (R Z826 u78 78) 80),(R (R Z4979 u27 27) u91 91),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1853,(R (R Z6590 u30 30) u94 94),Z1853,Z1853⟩,(R u113 Z2519 113)⟩,⟨⟨Z189,Z3764,Z189,Z189⟩,⟨Z1023,(R (R Z5176 u78 78) u126 126),Z1023,Z1023⟩,⟨Z1993,(R (R (R Z6973 u30 30) u88 88) u94 94),Z1993,Z1993⟩,(R u113 Z2718 113)⟩,⟨⟨Z365,Z4120,Z365,Z365⟩,⟨Z1305,(R (R Z5587 u27 27) u91 91),Z1305,Z1305⟩,⟨Z2176,Z7468,Z2176,Z2176⟩,Z2963⟩,⟨⟨Z565,Z4620,Z565,Z565⟩,⟨Z1518,(R Z5777 u126 126),Z1518,Z1518⟩,⟨(R u109 Z2317 109),(R (R Z7777 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3606,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z907,(R (R Z5001 u27 27) u91 91),Z907,Z907⟩,⟨Z1878,(R Z6719 u88 88),Z1878,Z1878⟩,(R u113 Z2553 113)⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1070 87),(R (R Z5247 u27 27) u91 91),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2044,Z7076,Z2044,Z2044⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R u80 Z394 80),(R (R Z4266 u27 27) u91 91),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1341,Z5607,Z1341,Z1341⟩,⟨(R u43 Z2216 43),(R (R Z7588 u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u80 Z604 80),(R (R Z4772 u27 27) u91 91),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1614,Z6130,Z1614,Z1614⟩,⟨(R u45 Z2335 45),Z7835,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R Z5063 u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u109 Z1918 109),(R Z6794 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2613 113)⟩,⟨⟨Z286,Z3880,Z286,Z286⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5340 u27 27) u91 91),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u56 Z2063 56),(R (R Z7193 u30 30) u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u56 Z2843 56)⟩,⟨⟨Z470,Z4448,Z470,Z470⟩,⟨(R u60 Z1426 60),(R (R Z5658 u27 27) u91 91),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2237 107),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 Z663 109),(R (R Z4842 u27 27) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6332,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u109 (R u107 Z2421 107) 109),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z808 80),(R Z4920 u78 78),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u43 Z1792 43),(R (R Z6534 u30 30) u94 94),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2507 113)⟩,⟨⟨Z175,Z3715,Z175,Z175⟩,⟨Z1001,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1001,Z1001⟩,⟨Z1980,Z6886,Z1980,Z1980⟩,Z2681⟩,⟨⟨(R u87 Z342 87),(R Z4064 u22 22),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z5435 u22 22),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R Z2101 u120 120),(R Z7424 u88 88),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u113 Z2937 113)⟩,⟨⟨Z512,(R (R (R Z4506 u27 27) u91 91) u126 126),Z512,Z512⟩,⟨(R Z1490 u30 30),(R (R (R Z5696 u27 27) u91 91) u126 126),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2275 107),(R (R Z7739 u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3553,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4984,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1861,Z6614,Z1861,Z1861⟩,(R u49 Z2525 49)⟩,⟨⟨Z193,Z3771,Z193,Z193⟩,⟨Z1030,Z5195,Z1030,Z1030⟩,⟨Z2000,(R Z6978 u88 88),Z2000,Z2000⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4143 u27 27) u78 78) u91 91),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1310,(R (R Z5591 u27 27) u91 91),Z1310,Z1310⟩,⟨Z2196,Z7477,Z2196,Z2196⟩,Z2992⟩,⟨⟨(R Z586 u16 16),Z4656,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1582,Z5962,Z1582,Z1582⟩,⟨(R u109 Z2322 109),(R (R Z7783 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3323⟩⟩,⟨⟨⟨Z87,Z3614,Z87,Z87⟩,⟨Z922,Z5007,Z922,Z922⟩,⟨Z1882,Z6734,Z1882,Z1882⟩,(R u113 Z2557 113)⟩,⟨⟨Z249,Z3861,Z249,Z249⟩,⟨Z1077,(R (R Z5251 u27 27) u91 91),Z1077,Z1077⟩,⟨Z2049,(R Z7112 u88 88),Z2049,Z2049⟩,(R u56 Z2793 56)⟩,⟨⟨(R u1 Z414 1),(R Z4308 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1348,(R Z5623 u126 126),Z1348,Z1348⟩,⟨(R u43 Z2223 43),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u80 Z610 80),(R (R Z4787 u27 27) u91 91),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1630,Z6194,Z1630,Z1630⟩,(R u45 Z2339 45),Z3385⟩⟩,⟨⟨⟨Z146,Z3668,Z146,Z146⟩,⟨(R u87 Z968 87),(R Z5072 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1939,(R Z6819 u88 88),Z1939,Z1939⟩,Z2626⟩,⟨⟨(R Z295 u78 78),Z3884,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1188 87),(R (R Z5354 u27 27) u91 91),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2067,Z7246,Z2067,Z2067⟩,(R u56 Z2850 56)⟩,⟨⟨Z477,(R (R Z4471 u27 27) u91 91),Z477,Z477⟩,⟨(R u60 Z1431 60),(R (R Z5664 u27 27) u91 91),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2241 107),(R Z7674 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3153 u126 126)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4848 u27 27) u91 91),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1754,Z6358,Z1754,Z1754⟩,(R (R Z2458 u16 16) u64 64),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u80 Z812 80),Z4928,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u107 Z1818 107),(R (R Z6570 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2511 113)⟩,⟨⟨Z180,Z3739,Z180,Z180⟩,⟨Z1005,(R Z5141 u78 78),Z1005,Z1005⟩,⟨Z1985,Z6895,Z1985,Z1985⟩,(R u49 Z2693 49)⟩,⟨⟨Z348,(R (R Z4074 u27 27) u91 91),Z348,Z348⟩,⟨(R Z1278 u27 27),(R (R (R Z5446 u22 22) u27 27) u91 91),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7435 u30 30) u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u60 Z2949 60)⟩,⟨⟨(R u43 Z525 43),(R (R Z4511 u27 27) u91 91),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1507,(R (R (R Z5707 u27 27) u91 91) u126 126),Z1507,Z1507⟩,⟨(R u45 Z2301 45),Z7759,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3255⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3560,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4991 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1866,Z6658,Z1866,Z1866⟩,(R u49 Z2529 49)⟩,⟨⟨(R u1 Z206 1),Z3823,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1037 u88 88),(R (R Z5235 u27 27) u91 91),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2018,(R (R Z7003 u30 30) u94 94),Z2018,Z2018⟩,(R u56 Z2745 56)⟩,⟨⟨Z380,(R Z4168 u78 78),Z380,Z380⟩,⟨Z1317,(R (R Z5597 u27 27) u91 91),Z1317,Z1317⟩,⟨Z2202,(R Z7508 u88 88),Z2202,Z2202⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z591 u16 16),Z4738,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u87 Z1600 87),Z5990,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2326 109),(R (R Z7788 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z927,Z5023,Z927,Z927⟩,⟨Z1886,Z6745,Z1886,Z1886⟩,(R u49 Z2576 49)⟩,⟨⟨(R Z268 u22 22),Z3868,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1128,(R (R Z5257 u27 27) u91 91),Z1128,Z1128⟩,⟨Z2053,(R (R Z7141 u30 30) u94 94),Z2053,Z2053⟩,(R u87 Z2828 87)⟩,⟨⟨(R u65 Z440 65),(R Z4340 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1355 u94 94),Z5638,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2227 107),(R Z7648 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u45 Z622 45),Z4827,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6296,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R (R Z2381 u78 78) u126 126),Z3395⟩⟩,⟨⟨⟨Z156,Z3675,Z156,Z156⟩,⟨Z989,(R (R Z5086 u78 78) u126 126),Z989,Z989⟩,⟨Z1956,(R Z6824 u88 88),Z1956,Z1956⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z300,Z3976,Z300,Z300⟩,⟨(R u87 Z1192 87),(R (R Z5358 u27 27) u91 91),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2077,(R (R Z7259 u30 30) u94 94),Z2077,Z2077⟩,(R u56 Z2859 56)⟩,⟨⟨Z488,(R (R Z4475 u27 27) u91 91),Z488,Z488⟩,⟨Z1450,(R (R (R Z5670 u27 27) u91 91) u126 126),Z1450,Z1450⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7682 u88 88),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4863,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1770,Z6382,Z1770,Z1770⟩,(R u128 (R u80 Z2480 80) 128),Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3519,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u80 Z822 80),(R (R (R Z4954 u22 22) u27 27) u91 91),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1837,(R (R Z6581 u30 30) u94 94),Z1837,Z1837⟩,(R u113 Z2515 113)⟩,⟨⟨Z185,Z3760,Z185,Z185⟩,⟨Z1009,(R (R Z5155 u78 78) u126 126),Z1009,Z1009⟩,⟨Z1989,Z6940,Z1989,Z1989⟩,(R u113 Z2708 113)⟩,⟨⟨Z357,Z4092,Z357,Z357⟩,⟨Z1299,(R (R (R (R Z5452 u22 22) u27 27) u91 91) u126 126),Z1299,Z1299⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7455 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u60 Z2958 60)⟩,⟨⟨(R u107 Z547 107),Z4592,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1514 u94 94),(R Z5766 u126 126),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2312 45),(R (R Z7772 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3585,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z883,(R (R Z4995 u27 27) u91 91),Z883,Z883⟩,⟨Z1874,Z6690,Z1874,Z1874⟩,(R u113 Z2549 113)⟩,⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1042,Z5239,Z1042,Z1042⟩,⟨Z2028,Z7023,Z2028,Z2028⟩,Z2779⟩,⟨⟨Z386,(R (R Z4208 u27 27) u91 91),Z386,Z386⟩,⟨Z1327,Z5601,Z1327,Z1327⟩,⟨Z2206,(R (R Z7534 u30 30) u94 94),Z2206,Z2206⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R u80 Z597 80),(R (R (R Z4756 u27 27) u78 78) u91 91),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u87 Z1607 87),(R (R Z6066 u30 30) u94 94),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2331 45),(R (R Z7794 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z932,Z5037,Z932,Z932⟩,⟨Z1890,(R (R Z6784 u30 30) u94 94),Z1890,Z1890⟩,(R u113 Z2603 113)⟩,⟨⟨Z276,Z3876,Z276,Z276⟩,⟨(R (R Z1143 u88 88) u94 94),Z5270,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u56 Z2057 56),Z7158,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u87 Z2832 87)⟩,⟨⟨Z455,(R (R Z4422 u27 27) u91 91),Z455,Z455⟩,⟨(R Z1359 u94 94),(R (R Z5654 u27 27) u91 91),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2232 107),(R (R (R Z7654 u30 30) u88 88) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u45 Z634 45),(R (R Z4838 u27 27) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1678,Z6318,Z1678,Z1678⟩,(R u45 (R u43 Z2395 43) 45),Z3412⟩⟩,⟨⟨⟨Z161,Z3683,Z161,Z161⟩,⟨Z993,(R Z5116 u78 78),Z993,Z993⟩,⟨Z1966,(R (R Z6850 u30 30) u94 94),Z1966,Z1966⟩,Z2664⟩,⟨⟨(R Z321 u23 23),(R (R Z4004 u27 27) u91 91),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5376,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2084,Z7276,Z2084,Z2084⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z500,(R (R Z4484 u27 27) u91 91),Z500,Z500⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R (R Z5678 u27 27) u91 91) u126 126),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u43 Z2249 43),(R (R Z7701 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z748 u16 16),(R Z4874 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1775,(R (R Z6414 u30 30) u94 94),Z1775,Z1775⟩,(R u49 Z2492 49),Z3462⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28555 ok28555)
