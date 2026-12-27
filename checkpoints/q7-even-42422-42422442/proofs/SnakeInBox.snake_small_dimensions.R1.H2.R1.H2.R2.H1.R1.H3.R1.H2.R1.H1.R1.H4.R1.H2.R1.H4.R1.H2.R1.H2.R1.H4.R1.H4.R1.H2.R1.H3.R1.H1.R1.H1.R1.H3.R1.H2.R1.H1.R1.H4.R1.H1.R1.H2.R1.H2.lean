import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s30861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 57349) (lf 57349)) (node (lf 59926672416805) (lf 1134993975838146590) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929432590) (lf 10738196536) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192090831) (lf 127553281785876) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 13624254603) (lf 89620801552414) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 105558753935404) (lf 1482805) (lf 1482805)) (node (lf 9076798002143725928598) (lf 792721504474628104) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104933028021) (lf 6567833613938326896676) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 450583) (lf 1080963973643788342) (lf 450583) (lf 450583)) (node (lf 139101174472885) (lf 9150666023434607001652) (lf 139101174472885) (lf 139101174472885)) (node (lf 1013431976714764448) (lf 6493992581253686394892) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139104664527037) (lf 107763548586026) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99517145063557) (lf 1144037463741677664) (lf 99517145063557) (lf 99517145063557)) (node (lf 15369543813) (lf 1008916274136907848) (lf 15369543813) (lf 15369543813)) (node (lf 108807751488355205487591464) (lf 855787292823371790) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326259) (lf 13154877508) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 2886000655) (lf 1008898681950535720) (lf 2886000655) (lf 2886000655)) (node (lf 62128917192783) (lf 116011094638640) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 855775199403425830) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5301723147) (lf 100066497314860) (lf 5301723147) (lf 5301723147)) (node (lf 134702322573461) (lf 1117005965339246636) (lf 134702322573461) (lf 134702322573461)) (node (lf 778333) (lf 846770197561163784) (lf 778333) (lf 778333)) (node (lf 16712130803) (lf 1044938478649671716) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330573028832359645192) (lf 1080969471201902627) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 516151) (lf 9298059833138968330294) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 6567833600744187363340) (lf 1925315) (lf 1925315)) (node (lf 140204578824383) (lf 1062952877964492848) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8486322021408760414342) (lf 9371702681051725103134) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259987013) (lf 1144027563506171982) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835670185) (lf 1071944682177413140) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440961) (lf 134156257230956) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 4362477609) (lf 9297978760649094119464) (lf 4362477609) (lf 4362477609)) (node (lf 132506252353737) (lf 134154580099188) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 1071953479075741744) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288440841) (lf 131952334995500) (lf 3288440841) (lf 3288440841)) (node (lf 93696104703966975552176150) (lf 1144050653250650156) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728667) (lf 104462731952136) (lf 1728667) (lf 1728667)) (node (lf 113643491687329514818043960) (lf 11140530214) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88521357615255) (lf 1135017070347386952) (lf 88521357615255) (lf 88521357615255)) (node (lf 1144019871287656606) (lf 9298276005921082507318) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16443580645) (lf 882808890453426188) (lf 16443580645) (lf 16443580645)) (node (lf 3408145) (lf 129754184122416) (lf 3408145) (lf 3408145))) (node (node (lf 57728185999369) (lf 810734799982854174) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 1144052852273938516) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 846770198366470164) (lf 16846282987) (lf 16846282987)) (lf 3490121))) (node (node (node (lf 335881) (lf 13086916643) (lf 335881) (lf 335881)) (node (lf 12886352040) (lf 1008905279020367916) (lf 12886352040) (lf 12886352040)) (node (lf 974931) (lf 720654014831771656) (lf 974931) (lf 974931)) (node (lf 66528306159701) (lf 1071964474192019524) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 172037) (lf 1008905283517022260) (lf 172037) (lf 172037)) (node (lf 8120639543) (lf 900818887158333492) (lf 8120639543) (lf 8120639543)) (node (lf 778319) (lf 6567707499954620760076) (lf 778319) (lf 778319)) (node (lf 1007723) (lf 9002812842170206535722) (lf 1007723) (lf 1007723))) (node (node (lf 123158188531870) (lf 136347495596067) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115624304800) (lf 1116998268757901376) (lf 106115624304800) (lf 106115624304800)) (node (lf 16577847527) (lf 765699907113009166) (lf 16577847527) (lf 16577847527)) (node (lf 3359007) (lf 134153036005432) (lf 3359007) (lf 3359007))) (node (node (lf 1400875) (lf 9150449838557864919070) (lf 1400875) (lf 1400875)) (node (lf 15906513093) (lf 116011094343692) (lf 15906513093) (lf 15906513093)) (node (lf 16175177957) (lf 9002812830075578630164) (lf 16175177957) (lf 16175177957)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786292748) (lf 9298167906335885885470) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 113813078204559) (lf 1310815) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773485263) (lf 134150351650836) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1155085) (lf 1080971123556745246) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 1135012667535654956) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901717) (lf 1062937482117349384) (lf 8120901717) (lf 8120901717)) (node (lf 1135043461982863540) (lf 8707655926492527198244) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10671546515) (lf 1144021519950659638) (lf 10671546515) (lf 10671546515)) (node (lf 16912982196) (lf 9372062981116543303732) (lf 16912982196) (lf 16912982196)) (node (lf 942187) (lf 7010501415318493364236) (lf 942187) (lf 942187)) (node (lf 1139548161054703804) (lf 801737494453698608) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1026913085091496068) (lf 1135043458626453624) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6912811079) (lf 1144024264971288648) (lf 6912811079) (lf 6912811079)) (node (lf 136904835915977) (lf 8781587005880947834894) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408183) (lf 15570796648) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483101701) (lf 3195253) (lf 2483101701) (lf 2483101701)) (node (lf 7449436175) (lf 6715425583125804515368) (lf 7449436175) (lf 7449436175)) (node (lf 6510223433) (lf 950373882396278832) (lf 6510223433) (lf 6510223433)) (node (lf 62129722499121) (lf 801734202898137130) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 86871016292486) (lf 109955994976291) (lf 86871016292486) (lf 86871016292486)) (node (lf 846776247694688404) (lf 131948912214060) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1007699) (lf 846773496096096264) (lf 1007699) (lf 1007699)) (node (lf 17114783987) (lf 8707718976887310499876) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671579275) (lf 1116999922857476160) (lf 10671579275) (lf 10671579275)) (node (lf 1040447) (lf 1008906378532257846) (lf 1040447) (lf 1040447)) (node (lf 1597603) (lf 7674638245168773726220) (lf 1597603) (lf 1597603)) (node (lf 1148553160883421374) (lf 7231979457584931782704) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 31338833174565) (lf 900806791724892190) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 9298239990318203011150) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150666052579047833768) (lf 6493992585651732906004) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (node (lf 7583834161) (lf 8855301938875533361192) (lf 7583834161) (lf 7583834161)) (node (lf 1728707) (lf 1062972120357503038) (lf 1728707) (lf 1728707)) (node (lf 1085498367919390896) (lf 103366039699506) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1225005487863463944) (lf 138546786959395) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1107989974220161174) (lf 8855256909476329340980) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956932425629850) (lf 130851011411976) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905708437720) (lf 8781713119864653971494) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 105014166282391) (lf 113262784577614) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356228145) (lf 8265042170506912530496) (lf 35738356228145) (lf 35738356228145)) (node (lf 15906676933) (lf 1071960074803331084) (lf 15906676933) (lf 15906676933)) (node (lf 3375385) (lf 1062947375842525234) (lf 3375385) (lf 3375385))) (node (node (lf 97318121824393) (lf 9371756724247253647390) (lf 97318121824393) (lf 97318121824393)) (node (lf 12175328513094792527882) (lf 9298276029010826690656) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15772246187) (lf 93468420816916) (lf 15772246187) (lf 15772246187)) (lf 3342667))) (node (node (node (lf 110512261111943) (lf 86864371671070) (lf 110512261111943) (lf 110512261111943)) (node (lf 131954281685160) (lf 1144013269854748716) (lf 131954281685160) (lf 131954281685160)) (node (lf 103367511432038938879508502) (lf 6567680476157833232392) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727597867061) (lf 1071984265401319528) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5704425477) (lf 1135006073083625524) (lf 5704425477) (lf 5704425477)) (node (lf 3825639465) (lf 9371846808334429126708) (lf 3825639465) (lf 3825639465)) (node (lf 1827023) (lf 8707529812508821061644) (lf 1827023) (lf 1827023)) (node (lf 17114816755) (lf 1098971775351849002) (lf 17114816755) (lf 17114816755))) (node (node (lf 319523) (lf 138546787287075) (lf 319523) (lf 319523)) (node (lf 565315) (lf 9150593972437638709312) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 10738581518) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 12751192120) (lf 3490079) (lf 3490079))) (node (node (lf 11476942986) (lf 8265042151815214858270) (lf 11476942986) (lf 11476942986)) (node (lf 15906414733) (lf 14161117196) (lf 15906414733) (lf 15906414733)) (node (lf 1957999) (lf 936830091722686484) (lf 1957999) (lf 1957999)) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 1138823) (lf 1138823)) (node (lf 3288686607) (lf 9372026940224896368670) (lf 3288686607) (lf 3288686607)) (node (lf 8191291231262545068174) (lf 11006533668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080995317913796814) (lf 90170691354660) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 368653) (lf 810740302842593320) (lf 368653) (lf 368653)) (node (lf 64325255864357) (lf 1008916274136809516) (lf 64325255864357) (lf 64325255864357)) (node (lf 794713) (lf 90169080578056) (lf 794713) (lf 794713)) (node (lf 2023543) (lf 7010564478907416199204) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 105558753935395) (lf 12282159239) (lf 12282159239)) (node (lf 4362592287) (lf 8265006136212335362102) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 6494019602851450667020) (lf 1990885) (lf 1990885)) (node (lf 2089087) (lf 103365904629808) (lf 2089087) (lf 2089087))) (node (node (lf 3691323431) (lf 6641584558137745408030) (lf 3691323431) (lf 3691323431)) (node (lf 13893181639) (lf 9150666034429723279432) (lf 13893181639) (lf 13893181639)) (node (lf 132506789388489) (lf 738678309751390228) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359035) (lf 9003074061943710777406) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (node (lf 7449600015) (lf 8855247895680004816936) (lf 7449600015) (lf 7449600015)) (node (lf 15101206735) (lf 14161510456) (lf 15101206735) (lf 15101206735)) (node (lf 13577312605488242360368) (lf 882798996190953514) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 113260302033030) (lf 5637505059) (lf 113260302033030) (lf 113260302033030)) (node (lf 9002857884217955877012) (lf 1080987063388209196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 7010564463514253410312) (lf 1810643) (lf 1810643)) (node (lf 16577781943) (lf 6567806593440074252326) (lf 16577781943) (lf 16577781943))) (node (node (lf 19059671060) (lf 927851487487967304) (lf 19059671060) (lf 19059671060)) (node (lf 69823216672799) (lf 1144014369366638646) (lf 69823216672799) (lf 69823216672799)) (node (lf 7047258181) (lf 846774595876175884) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 9002866888664269963312) (lf 3252619) (lf 3252619))) (node (node (lf 31339370061861) (lf 1080950779504066590) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527527676485861384) (lf 1117015860944044116) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742795) (lf 7674584206371291693076) (lf 7315742795) (lf 7315742795)) (lf 3260741))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 62125695672361) (lf 1008898681950863400) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762089264516544363790356) (lf 1099008065611399276) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846332147) (lf 129753110380600) (lf 16846332147) (lf 16846332147))) (node (node (lf 1225023082331209736) (lf 139646432804899) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 35737953558581) (lf 7379562419573154644020) (lf 35737953558581) (lf 35737953558581)) (node (lf 794717) (lf 6493893502061884063756) (lf 794717) (lf 794717)) (node (lf 2056315) (lf 7010555475006696325162) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104918) (lf 1144027568137027662) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926223028272) (lf 9371846814931498893376) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369543845) (lf 9002866868873060663308) (lf 15369543845) (lf 15369543845)) (node (lf 3490073) (lf 12617924658) (lf 3490073) (lf 3490073))) (node (node (lf 128104984289445) (lf 8855256897381701435422) (lf 128104984289445) (lf 128104984289445)) (node (lf 15772278987) (lf 74772361183240) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930661) (lf 7010555462912068419604) (lf 68727060930661) (lf 68727060930661)) (lf 3490127))) (node (node (node (lf 900812293645844612) (lf 810737553727979550) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7717969971) (lf 100061195714604) (lf 7717969971) (lf 7717969971)) (node (lf 2023641) (lf 7674485120582419595272) (lf 2023641) (lf 2023641)) (node (lf 68727329169461) (lf 16375873652) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12080816274) (lf 927848737836482614) (lf 12080816274) (lf 12080816274)) (node (lf 8120705081) (lf 1080962874132299828) (lf 8120705081) (lf 8120705081)) (node (lf 12986944728738600517712) (lf 765699906978791436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347548) (lf 936852087995236394) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1368227) (lf 139646433132579) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 9298239982621621616704) (lf 1630403) (lf 1630403)) (node (lf 66528037642341) (lf 765690005736996878) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326245) (lf 1099008059235991608) (lf 3326245) (lf 3326245))) (node (node (lf 128654337392778) (lf 927828390294700062) (lf 128654337392778) (lf 128654337392778)) (node (lf 1062963874826322060) (lf 1062965520469164052) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7584211047) (lf 936852086518841364) (lf 7584211047) (lf 7584211047)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 1204363) (lf 1204363)) (node (lf 7449485351) (lf 819747494782402600) (lf 7449485351) (lf 7449485351)) (node (lf 1712209) (lf 122606955462698) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 1098968479770247204) (lf 1974385) (lf 1974385))) (node (node (lf 122887) (lf 92369916166184) (lf 122887) (lf 122887)) (node (lf 103915996995749) (lf 1144024264971190316) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101272265) (lf 7674593206973476683784) (lf 15101272265) (lf 15101272265)) (node (lf 8523800691) (lf 103365099323428) (lf 8523800691) (lf 8523800691))) (node (node (lf 5973155861) (lf 1008911876090232867) (lf 5973155861) (lf 5973155861)) (node (lf 69823350956087) (lf 9371810780636921724982) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990887) (lf 7010528436916257636364) (lf 1990887) (lf 1990887)) (node (lf 14093884494345342271550) (lf 11811618864) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 127005875314855) (lf 756691604454309918) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893165191) (lf 9372081006510169096264) (lf 13893165191) (lf 13893165191)) (node (lf 128108474212521) (lf 87970862792724) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522875) (lf 127557308317776) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074084997) (lf 3473785) (lf 11074084997) (lf 11074084997)) (node (lf 3288703017) (lf 7600878305864728363048) (lf 3288703017) (lf 3288703017)) (node (lf 132506252353743) (lf 1826872) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107185) (lf 11409817642) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5435940877) (lf 123151745122339) (lf 5435940877) (lf 5435940877)) (node (lf 31339772796967) (lf 1117024657037197356) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056415) (lf 936852085713534984) (lf 2056415) (lf 2056415)) (node (lf 66528440295481) (lf 792724797640802342) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1288081172555022350) (lf 109964249694280) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 140200686117023) (lf 9371954895824997842998) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315693605) (lf 855760899175546892) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 8781587024572645507120) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999397) (lf 6715425577628246376478) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560226109437932765320) (lf 1135039055815114836) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 7010510426915794632724) (lf 16040960235) (lf 16040960235)) (lf 3375433))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362477609) (lf 9371954888128416448552) (lf 4362477609) (lf 4362477609)) (node (lf 729159) (lf 5460866824533992112136) (lf 729159) (lf 729159)) (node (lf 16846315699) (lf 129754989854828) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 864790095440904244) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 8855301945472603127860) (lf 4362543159) (lf 4362543159)) (node (lf 1843421) (lf 720657313635139596) (lf 1843421) (lf 1843421)) (node (lf 8523833459) (lf 801734195918815274) (lf 8523833459) (lf 8523833459))) (node (node (lf 123708011454623) (lf 123158389325908) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421857) (lf 9298086860234290741312) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040927463) (lf 7010429358823966933006) (lf 16040927463) (lf 16040927463)) (node (lf 3440925) (lf 129754318340146) (lf 3440925) (lf 3440925))) (node (node (lf 1044931881915957412) (lf 7379562407478526738462) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14027415693) (lf 116009215295500) (lf 14027415693) (lf 14027415693)) (node (lf 139104396091627) (lf 801722101290909716) (lf 139104396091627) (lf 139104396091627)) (lf 3424597))) (node (node (node (lf 2885787659) (lf 878307491057238046) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177462849698) (lf 1135007169977434156) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1728663) (lf 7674512142180183867400) (lf 1728663) (lf 1728663)) (node (lf 139104933028083) (lf 846770199440212004) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237015) (lf 107214598209590) (lf 1237015) (lf 1237015)) (node (lf 172631513350194) (lf 8855446060660679245876) (lf 172631513350194) (lf 172631513350194)) (node (lf 123709890896033) (lf 855771899526365196) (lf 123709890896033) (lf 123709890896033)) (node (lf 1711436585663037532) (lf 12617859114) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 29140078370853) (lf 1117015863829921888) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 9372081002112122585152) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 8707655914397899292686) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359023) (lf 1062953978281427006) (lf 3359023) (lf 3359023))) (node (node (lf 24741897609229) (lf 9371873817837565493278) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556295) (lf 91270203203622) (lf 61028197556295) (lf 61028197556295)) (node (lf 8523735147) (lf 8707718968091217477652) (lf 8523735147) (lf 8523735147)) (lf 3473761))))) (node (node (node (node (node (lf 155655) (lf 3228003) (lf 155655) (lf 155655)) (node (lf 59926672416781) (lf 1144001175227105310) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644899552838074382) (lf 14161510560) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735783) (lf 9003074038853966594068) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11476787339) (lf 86867056287774) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 1008911876090232876) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 87970057486344) (lf 1777753) (lf 1777753)) (node (lf 136905641205941) (lf 792723698129174564) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 2080563219) (lf 1116999922186387510) (lf 2080563219) (lf 2080563219)) (node (lf 12886450356) (lf 9298239976024551850036) (lf 12886450356) (lf 12886450356)) (node (lf 1013431976714698912) (lf 6567779557548658819084) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139104664395965) (lf 9003074050948594499626) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125906229469349) (lf 1117024662070427760) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026930679425286276) (lf 1080973869248577608) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205353373736) (lf 936852086116188174) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424565) (lf 1044949475376562256) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449436199) (lf 1116985074618040360) (lf 7449436199) (lf 7449436199)) (node (lf 6510223439) (lf 950363986791481392) (lf 6510223439) (lf 6510223439)) (node (lf 62129856716849) (lf 1062940782262845478) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5301854223) (lf 107214597963820) (lf 5301854223) (lf 5301854223)) (node (lf 103915996881045) (lf 1135020364117164076) (lf 103915996881045) (lf 103915996881045)) (node (lf 761931) (lf 7010528434717234380808) (lf 761931) (lf 761931)) (node (lf 17114800375) (lf 1062952877159186468) (lf 17114800375) (lf 17114800375))) (node (node (lf 1261056277933637640) (lf 1080969474624847936) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4228309023) (lf 927841584434233398) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 792710503989641228) (lf 1925283) (lf 1925283)) (node (lf 1148555360443678942) (lf 1071960077219250224) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1035927981061849222) (lf 810734797835304990) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 9150593980134220103758) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052579048063176) (lf 1098966279941685268) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473729))) (node (node (node (lf 11074183301) (lf 3375485) (lf 11074183301) (lf 11074183301)) (node (lf 401449) (lf 7379562412976084877352) (lf 401449) (lf 401449)) (node (lf 1080987069898670280) (lf 1728700) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057856689) (lf 1098975076840013872) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5435924489) (lf 131954482479148) (lf 5435924489) (lf 5435924489)) (node (lf 93696104730989123407757334) (lf 1144052852273938476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056395) (lf 107761266884616) (lf 2056395) (lf 2056395)) (node (lf 13872496543862660726840) (lf 855787294433984550) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88521357615247) (lf 1144024269602144328) (lf 88521357615247) (lf 88521357615247)) (node (lf 139650863194270) (lf 9372062982216054931510) (lf 139650863194270) (lf 139650863194270)) (node (lf 15638241477) (lf 936852085981970444) (lf 15638241477) (lf 15638241477)) (node (lf 3440913) (lf 130853695766576) (lf 3440913) (lf 3440913))) (node (node (lf 97318121824421) (lf 8855247890182446678046) (lf 97318121824421) (lf 97318121824421)) (node (lf 7181295691) (lf 9150666047623862812768) (lf 7181295691) (lf 7181295691)) (node (lf 16040943819) (lf 7010528441314304147476) (lf 16040943819) (lf 16040943819)) (lf 3539273))) (node (node (node (lf 598025) (lf 136352529055779) (lf 598025) (lf 598025)) (node (lf 131954281685160) (lf 1080962874132037676) (lf 131954281685160) (lf 131954281685160)) (node (lf 974919) (lf 6124958618387998687240) (lf 974919) (lf 974919)) (node (lf 68727329415253) (lf 13154648132) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 434197) (lf 1008913530995081268) (lf 434197) (lf 434197)) (node (lf 35737953542185) (lf 8855337974269622157364) (lf 35737953542185) (lf 35737953542185)) (node (lf 1040479) (lf 666609714423037964) (lf 1040479) (lf 1040479)) (node (lf 17114833147) (lf 97867943788586) (lf 17114833147) (lf 17114833147))) (node (node (lf 123158188531870) (lf 136350381572180) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115624206496) (lf 1135012667535818816) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040911047) (lf 792721504877281294) (lf 16040911047) (lf 16040911047)) (node (lf 3408159) (lf 1540152) (lf 3408159) (lf 3408159))) (node (node (lf 368683) (lf 9298023791147809767454) (lf 368683) (lf 368683)) (node (lf 14027366541) (lf 950363984375562252) (lf 14027366541) (lf 14027366541)) (node (lf 16980517101) (lf 97866467393556) (lf 16980517101) (lf 16980517101)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 11068532857727317475340) (lf 9371954882630858309662) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 131405532717199) (lf 116011094540324) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452495) (lf 765702107344224292) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 106507) (lf 1116999920575774750) (lf 106507) (lf 106507)) (node (lf 64324987412517) (lf 1144019866924613676) (lf 64324987412517) (lf 64324987412517)) (node (lf 729173) (lf 1071944681372106760) (lf 729173) (lf 729173)) (node (lf 1117027414004498612) (lf 96768029491236) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12282159251) (lf 900825489529700416) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 7379562420672666271798) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 8707601870102859120652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054572732) (lf 7010564485504485965872) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8412526037914533249156) (lf 1144050657881211000) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6912860231) (lf 9150593976835685220424) (lf 6912860231) (lf 6912860231)) (node (lf 136904835915945) (lf 114358739402766) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424567) (lf 15839232108) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3277173) (lf 4630585349) (lf 4630585349)) (node (lf 4228177935) (lf 7379508369780556333096) (lf 4228177935) (lf 4228177935)) (node (lf 7583965257) (lf 1098994319367241776) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488510992464) (lf 93469226237994) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 927828394254614662) (lf 109962102112300) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098981675319574692) (lf 136347495596076) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1007691) (lf 7010555456314998652936) (lf 1007691) (lf 1007691)) (node (lf 16577880247) (lf 104464611000356) (lf 16577880247) (lf 16577880247))) (node (node (lf 86871821664394) (lf 1135012670153392192) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523341855) (lf 1080963973643927606) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 8707655913298387664908) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9408965512754617893054) (lf 7674701315354766327856) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727112241189) (lf 927828389891768350) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 9298276019115222040654) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052578913616040) (lf 6567779561946705330196) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178821))) (node (node (node (lf 9597689991) (lf 3473789) (lf 9597689991) (lf 9597689991)) (node (lf 925745) (lf 900812290088566824) (lf 925745) (lf 925745)) (node (lf 1990867) (lf 14966833214) (lf 1990867) (lf 1990867)) (node (lf 1085498367650955440) (lf 11946688562) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1225023080049508360) (lf 138549404860460) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1107986125593821334) (lf 9150404814656219037748) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810525) (lf 134149546344456) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933528) (lf 6567833617236861780010) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 105014166282383) (lf 1008919579315667022) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441187619047669808) (lf 8855337980866691924032) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676901) (lf 1098981672567603212) (lf 15906676901) (lf 15906676901)) (node (lf 3408153) (lf 1098976173398360114) (lf 3408153) (lf 3408153))) (node (node (lf 128104984289447) (lf 7084369466302363254814) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695947) (lf 9372063005305799114848) (lf 1695947) (lf 1695947)) (node (lf 9224444023324234301610) (lf 6567833605142233874452) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359055))) (node (node (node (lf 92368171745412) (lf 89620801224734) (lf 92368171745412) (lf 92368171745412)) (node (lf 131954281685160) (lf 864791188308672556) (lf 131954281685160) (lf 131954281685160)) (node (lf 1777875) (lf 639585917635510280) (lf 1777875) (lf 1777875)) (node (lf 66528306045013) (lf 15570567272) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5704687637) (lf 1135014320561684532) (lf 5704687637) (lf 5704687637)) (node (lf 8120639541) (lf 9298086853637220974644) (lf 8120639541) (lf 8120639541)) (node (lf 2089183) (lf 9002677717688710758412) (lf 2089183) (lf 2089183)) (node (lf 17114816747) (lf 11408965674) (lf 17114816747) (lf 17114816747))) (node (node (lf 352291) (lf 138549404860500) (lf 352291) (lf 352291)) (node (lf 581699) (lf 9298167925027583557696) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 846767998940528654) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 13153894456) (lf 3522847) (lf 3522847))) (node (node (lf 15704875170) (lf 8855337962174994251806) (lf 15704875170) (lf 15704875170)) (node (lf 15906611341) (lf 950340894765252622) (lf 15906611341) (lf 15906611341)) (node (lf 69826572574827) (lf 1062930883168108564) (lf 69826572574827) (lf 69826572574827)) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (node (lf 7449485355) (lf 9298275992726942973982) (lf 7449485355) (lf 7449485355)) (node (lf 8781650092566125297806) (lf 14161313828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144046262788374734) (lf 103365100175396) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 9463480452) (lf 878301994170105896) (lf 9463480452) (lf 9463480452)) (node (lf 64325255864341) (lf 1080973869248479276) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120901705) (lf 6272640657369000624136) (lf 8120901705) (lf 8120901705)) (node (lf 8523817079) (lf 8707664933691781955620) (lf 8523817079) (lf 8523817079))) (node (node (lf 819742003734659206) (lf 105564055699520) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523358271) (lf 8855301946572114755638) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 6567806579146423091212) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902529118) (lf 855780690384846896) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3691307015) (lf 6715371534432717832222) (lf 3691307015) (lf 3691307015)) (node (lf 15503794375) (lf 9298239987019668127816) (lf 15503794375) (lf 15503794375)) (node (lf 132506789388457) (lf 765699907515662356) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391803) (lf 129755123646526) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567661961254) (lf 9150395800859894513704) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 16174948559) (lf 129756532932664) (lf 16174948559) (lf 16174948559)) (node (lf 13577312604388730732592) (lf 1044928582776586282) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 927828394254614662) (lf 10939433004) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098981675319459988) (lf 1117015860944044076) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810635) (lf 97865662087176) (lf 1810635) (lf 1810635)) (node (lf 9372063017957968363702) (lf 765703199876530214) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 19059671052) (lf 109956800512035) (lf 19059671052) (lf 19059671052)) (node (lf 8523341855) (lf 8855446061760190873654) (lf 8523341855) (lf 8523341855)) (node (lf 7047258149) (lf 7010564465713276665868) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 104465416306736) (lf 3285391) (lf 3285391))) (node (node (lf 26940786647049) (lf 1116979577059901470) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 1135030259721961556) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 9002749779680795328532) (lf 7315742763) (lf 7315742763)) (lf 3293509))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 4362477613) (lf 1080956277062533160) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726248130400632852) (lf 15839420524) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 134151156957240) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 139648916504620) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 7600923348458071916596) (lf 3825655861) (lf 3825655861)) (node (lf 8389369941) (lf 846754804666581004) (lf 8389369941) (lf 8389369941)) (node (lf 8523849851) (lf 8707655929791062081578) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843104910) (lf 123151745450019) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1441187619047669808) (lf 927847081992372288) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892455) (lf 104463000387596) (lf 1892455) (lf 1892455)) (node (lf 3522841) (lf 8707718984583891894322) (lf 3522841) (lf 3522841))) (node (node (lf 128104447385737) (lf 9150404802561591132190) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893197963) (lf 74773166489608) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930605) (lf 8707655917696434176020) (lf 68727060930605) (lf 68727060930605)) (lf 3539279))) (node (node (node (lf 109962438189190) (lf 819744752982736926) (lf 109962438189190) (lf 109962438189190)) (node (lf 92487031301390908245950482) (lf 1008906378532012076) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1777815) (lf 78074452492296) (lf 1777815) (lf 1777815)) (node (lf 112434676557187077582389300) (lf 6494019616045590200356) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 98966046916740) (lf 100061195714595) (lf 98966046916740) (lf 98966046916740)) (node (lf 8120639529) (lf 1116991671688134708) (lf 8120639529) (lf 8120639529)) (node (lf 12986944728738600517712) (lf 792721504743063564) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711436586065756268) (lf 1044938479052324906) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1400995) (lf 139646433132611) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 9372026958916594040896) (lf 1663171) (lf 1663171)) (node (lf 66528037642313) (lf 846770197963816974) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162407) (lf 15838576696) (lf 3162407) (lf 3162407))) (node (node (lf 26941055131685) (lf 8855364983772758523934) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472298791052) (lf 14161182740) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 69826572574799) (lf 1071960075340202004) (lf 69826572574799) (lf 69826572574799)) (lf 3375457)))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 4228259855) (lf 864783491727196200) (lf 4228259855) (lf 4228259855)) (node (lf 53331750412361) (lf 14161362986) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946281) (lf 11007164452) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 253967) (lf 1008913530189774888) (lf 253967) (lf 253967)) (node (lf 103915996995733) (lf 113255335444524) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711950553) (lf 91268592222216) (lf 16711950553) (lf 16711950553)) (node (lf 8523800679) (lf 1062939679261130788) (lf 8523800679) (lf 8523800679))) (node (node (lf 1261038683465875464) (lf 1008911880586788928) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362592287) (lf 7600959378354602573878) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 8707628891700623392780) (lf 1892547) (lf 1892547)) (node (lf 115457101795695841518534718) (lf 882808892869345328) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 819747502366670982) (lf 8264898036627138740254) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8486430125394151096454) (lf 1080977167783460942) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803273) (lf 103364831641620) (lf 136905372803273) (lf 136905372803273)) (node (lf 3350935) (lf 129757942218856) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (node (lf 4362477613) (lf 819747496795750440) (lf 4362477613) (lf 4362477613)) (node (lf 15101206729) (lf 116011631607876) (lf 15101206729) (lf 15101206729)) (node (lf 132507192074449) (lf 801737501433020464) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3288457225) (lf 123156241842220) (lf 3288457225) (lf 3288457225)) (node (lf 34638441930791) (lf 1135039055815114796) (lf 34638441930791) (lf 34638441930791)) (node (lf 1826971) (lf 1044938476770623496) (lf 1826971) (lf 1826971)) (node (lf 66528306077753) (lf 846773498109362214) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1288081174635470870) (lf 1008916280780783688) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 140200551833759) (lf 9150666024534118629430) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852564549) (lf 1062926485121597452) (lf 7852564549) (lf 7852564549)) (node (lf 3514795) (lf 114361021104176) (lf 3514795) (lf 3514795))) (node (node (lf 57727112224777) (lf 7084360459103108497438) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 1144046255204073556) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 6494019607249497178132) (lf 16846266603) (lf 16846266603)) (lf 3408201))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 7583703081) (lf 819754091852234796) (lf 7583703081) (lf 7583703081)) (node (lf 974937) (lf 720652915320127496) (lf 974937) (lf 974937)) (node (lf 9224480056519836713138) (lf 1540256) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 927848737702264884) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 9150449850652492824628) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980386013) (lf 6051198665889813790732) (lf 16980386013) (lf 16980386013)) (node (lf 8523833451) (lf 846774597889441834) (lf 8523833451) (lf 8523833451))) (node (node (lf 12886220958) (lf 131948912214051) (lf 12886220958) (lf 12886220958)) (node (lf 106115691323553) (lf 9371873836529263165504) (lf 106115691323553) (lf 106115691323553)) (node (lf 16577798375) (lf 7674512145478718750734) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 134152364916786) (lf 3473693) (lf 3473693))) (node (node (lf 1044928033423917192) (lf 864777995511398430) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15906463941) (lf 122606285062156) (lf 15906463941) (lf 15906463941)) (node (lf 16175177963) (lf 846774596413046804) (lf 16175177963) (lf 16175177963)) (lf 3473749))) (node (node (node (lf 9597722763) (lf 900827138461597726) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 1144014369366392876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2023647) (lf 8781316786604770230280) (lf 2023647) (lf 2023647)) (node (lf 136905641320629) (lf 7010528450110397169700) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 188435) (lf 1008906383028650038) (lf 188435) (lf 188435)) (node (lf 172631513350186) (lf 9150593965840568942644) (lf 172631513350186) (lf 172631513350186)) (node (lf 123709622460577) (lf 1062937482385784844) (lf 123709622460577) (lf 123709622460577)) (node (lf 139105067245805) (lf 8707718980185845383210) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 88255274414894044227608610) (lf 1117015865977405536) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953940565910645915652) (lf 9150512912042392404040) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751488355205487820840) (lf 8781451897892126474254) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162419) (lf 12752224318) (lf 3162419) (lf 3162419))) (node (node (lf 59926403964965) (lf 1008893184392724510) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465414) (lf 93469226459178) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438291535) (lf 104463537258516) (lf 69826438291535) (lf 69826438291535)) (lf 3490145))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 8855446048566051340318) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967755) (lf 116012436684880) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192058063) (lf 129752305074196) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11476885643) (lf 107212987596830) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579221) (lf 1080969471201902636) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288981) (lf 103364831543304) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461493) (lf 846773497975144484) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2080563207) (lf 1135007172595253302) (lf 2080563207) (lf 2080563207)) (node (lf 138551351550132) (lf 9372026952319524274228) (lf 138551351550132) (lf 138551351550132)) (node (lf 1013431976446263456) (lf 738667308461096972) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 139104127525053) (lf 129753781469226) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 810740302977712260) (lf 1135039060579942512) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1630279) (lf 1117002666804412488) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 12617629710) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522869) (lf 1071971073140834384) (lf 3522869) (lf 3522869)))) (node (node (node (lf 872488965) (lf 3506545) (lf 872488965) (lf 872488965)) (node (lf 4228210703) (lf 1134999473395957800) (lf 4228210703) (lf 4228210703)) (node (lf 7583965263) (lf 1004407182319927344) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695761) (lf 1071947981517602854) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 113810124955787) (lf 105564055535660) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702859460773) (lf 1144027563506122796) (lf 134702859460773) (lf 134702859460773)) (node (lf 1007709) (lf 7674611221371986198536) (lf 1007709) (lf 1007709)) (node (lf 16712130791) (lf 1098981674178215972) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261056277933621256) (lf 1080969471201927232) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 8523341879) (lf 8855364996966898057270) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 846773496364531724) (lf 1990851) (lf 1990851)) (node (lf 1148555360443547838) (lf 1098981674983522352) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1384489) (lf 819741997224263710) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 9298167932724164952142) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063144) (lf 10738630676) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506497))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 7583703081) (lf 7600923341861002149928) (lf 7583703081) (lf 7583703081)) (node (lf 696403) (lf 1827004) (lf 696403) (lf 696403)) (node (lf 132507057660081) (lf 11812470832) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5436219405) (lf 136347495268387) (lf 5436219405) (lf 5436219405)) (node (lf 855784546461073558) (lf 819754093865517108) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1663131) (lf 114358336749576) (lf 1663131) (lf 1663131)) (node (lf 1121531563521933528) (lf 12617826342) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 105014166282395) (lf 113255335444515) (lf 105014166282395) (lf 105014166282395)) (node (lf 139650796011678) (lf 7600959383852160712768) (lf 139650796011678) (lf 139650796011678)) (node (lf 15638241445) (lf 1044938477039058956) (lf 15638241445) (lf 15638241445)) (node (lf 3457297) (lf 134152230699056) (lf 3457297) (lf 3457297))) (node (node (lf 92919941079177) (lf 9150395795362336374814) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302214667) (lf 9298240000213807661152) (lf 5302214667) (lf 5302214667)) (node (lf 16040943787) (lf 8707628896098669903892) (lf 16040943787) (lf 16040943787)) (lf 3244363))) (node (node (node (lf 4899282953) (lf 756691601501478942) (lf 4899282953) (lf 4899282953)) (node (lf 16107577512) (lf 1116991671687872556) (lf 16107577512) (lf 16107577512)) (node (lf 581655) (lf 6272532570977943535624) (lf 581655) (lf 581655)) (node (lf 68727597867109) (lf 13959954512) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 696341) (lf 1080962877555081268) (lf 696341) (lf 696341)) (node (lf 4362543157) (lf 9150485879449511854132) (lf 4362543157) (lf 4362543157)) (node (lf 778271) (lf 846758103201513484) (lf 778271) (lf 778271)) (node (lf 16980599027) (lf 103365501976618) (lf 16980599027) (lf 16980599027))) (node (node (lf 15033958561) (lf 136347495596099) (lf 15033958561) (lf 15033958561)) (node (lf 106115489988768) (lf 1144019866924777536) (lf 106115489988768) (lf 106115489988768)) (node (lf 16040911015) (lf 936836692953399310) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 936853181466918968) (lf 3440927) (lf 3440927))) (node (node (lf 352267) (lf 9371810767442782191646) (lf 352267) (lf 352267)) (node (lf 15906513037) (lf 1004407179904008204) (lf 15906513037) (lf 15906513037)) (node (lf 16980484325) (lf 103364025581588) (lf 16980484325) (lf 16980484325)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (node (lf 3288686631) (lf 9150666011339979096094) (lf 3288686631) (lf 3288686631)) (node (lf 131405532684431) (lf 950363985986175012) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017742) (lf 792723705108496420) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3020005387) (lf 1135014319085289502) (lf 3020005387) (lf 3020005387)) (node (lf 64324987412501) (lf 927851479636181036) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288969) (lf 10738532360) (lf 6510288969) (lf 6510288969)) (node (lf 1135041812513980596) (lf 801730897383931940) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10671546503) (lf 900827140743299136) (lf 10671546503) (lf 10671546503)) (node (lf 4362592311) (lf 7600923349557583544374) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 90169349013516) (lf 1892581) (lf 1892581)) (node (lf 1139548160517701820) (lf 8707664940288851722288) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1026919682161262724) (lf 1144052856904466556) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6912794631) (lf 9298167929425630068808) (lf 6912794631) (lf 6912794631)) (node (lf 128108608430249) (lf 8781713106670514438158) (lf 128108608430249) (lf 128108608430249)) (node (lf 3211577) (lf 15973449838) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483134469) (lf 3342709) (lf 2483134469) (lf 2483134469)) (node (lf 7449600039) (lf 810740297540993064) (lf 7449600039) (lf 7449600039)) (node (lf 7584096337) (lf 14161412144) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488510992432) (lf 103365502828586) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 113259295359110) (lf 109964249595948) (lf 113259295359110) (lf 113259295359110)) (node (lf 1098981675319574676) (lf 138546787287084) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12765696389844770111562) (lf 7674638242969750470664) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 17114783975) (lf 129753378816036) (lf 17114783975) (lf 17114783975))) (node (node (lf 19059081228) (lf 1135014321366990912) (lf 19059081228) (lf 19059081228)) (node (lf 4228309023) (lf 1116992771199762486) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 9002803818478277361676) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 8707718983484380266544) (lf 3162371) (lf 3162371))) (node (node (lf 57728185999399) (lf 86867056099358) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 9372081009808703979598) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 738671706507608084) (lf 1925227) (lf 1925227)) (lf 3195205))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 35737416605737) (lf 8265042157312772997160) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728659) (lf 1062965523690389572) (lf 1728659) (lf 1728659)) (node (lf 1085497268139327664) (lf 12617777208) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1225023082331226124) (lf 138546787147820) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1107989974220062870) (lf 9297978767246163886132) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321749) (lf 720654015100207116) (lf 6510321749) (lf 6510321749)) (node (lf 136905708339416) (lf 792726996664057898) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 105014032031895) (lf 1117005970372755534) (lf 105014032031895) (lf 105014032031895)) (node (lf 1441187619047669808) (lf 9150485886046581620800) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443547845) (lf 12617613324) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 11945836594) (lf 3424537) (lf 3424537))) (node (node (lf 128104447402121) (lf 819741999237611550) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925323) (lf 9372081019704308629600) (lf 1925323) (lf 1925323)) (node (lf 1941613) (lf 792714902036152340) (lf 1941613) (lf 1941613)) (lf 3440975))) (node (node (node (lf 109960357789828) (lf 86865915248670) (lf 109960357789828) (lf 109960357789828)) (node (lf 1466419) (lf 900819985864507436) (lf 1466419) (lf 1466419)) (node (lf 1827033) (lf 846754804398145544) (lf 1827033) (lf 1827033)) (node (lf 66528305913909) (lf 15839002732) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 98966046916740) (lf 878307492667850806) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362543145) (lf 9371873829932193398836) (lf 4362543145) (lf 4362543145)) (node (lf 1826975) (lf 81373255860236) (lf 1826975) (lf 1826975)) (node (lf 1144052860663513322) (lf 855787294702420010) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 417827) (lf 138546787287107) (lf 417827) (lf 417827)) (node (lf 614467) (lf 9371954901322555981888) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 8707610878401625505806) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 13959299128) (lf 3227941) (lf 3227941))) (node (node (lf 128654337392778) (lf 9150485867354883948574) (lf 128654337392778) (lf 128654337392778)) (node (lf 1062970472298791108) (lf 950356288330924052) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7584211051) (lf 1098959680723943444) (lf 7584211051) (lf 7584211051)) (lf 3490139)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (node (lf 4228259879) (lf 9372080983420424912926) (lf 4228259879) (lf 4228259879)) (node (lf 8781650092566125265038) (lf 11006631972) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144046262788341966) (lf 855774099891798052) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1171471) (lf 878307491728326696) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 1117002666804314156) (lf 64324987297813) (lf 64324987297813)) (node (lf 729161) (lf 6494001586253917896712) (lf 729161) (lf 729161)) (node (lf 8121147495) (lf 9002812838871671652388) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825393673) (lf 105558753960000) (lf 3825393673) (lf 3825393673)) (node (lf 4362592311) (lf 9150449851752004452406) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 765688906225369100) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902398014) (lf 1044931877552980016) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6912663591) (lf 7084306415907579953182) (lf 6912663591) (lf 6912663591)) (node (lf 13490512007) (lf 9372026963314640552008) (lf 13490512007) (lf 13490512007)) (node (lf 136904835899593) (lf 792721505279934484) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473723) (lf 130854635290686) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567661961230) (lf 9371756729744811786280) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 123709085573321) (lf 1728568) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107241) (lf 1062942981286101034) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1006739465) (lf 5637693484) (lf 1006739465) (lf 1006739465)) (node (lf 1499191) (lf 1135030259721961516) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 9127264264) (lf 2056413) (lf 2056413)) (node (lf 2039929) (lf 846770199574429734) (lf 2039929) (lf 2039929))) (node (node (lf 156136825323532) (lf 109962102210632) (lf 156136825323532) (lf 156136825323532)) (node (lf 106115691372703) (lf 9150593966940080570422) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852630117) (lf 8707664920497642422284) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 107763951239216) (lf 3293443) (lf 3293443))) (node (node (lf 57727649128485) (lf 1134993975837818910) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443769540) (lf 1144037459110920276) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960523) (lf 90169885884436) (lf 7449960523) (lf 7449960523)) (lf 3342661))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446957) (lf 1144006672785244200) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974708232082422267924) (lf 16376291444) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16846348531) (lf 1310776) (lf 16846348531) (lf 16846348531))) (node (node (lf 3422724115) (lf 139651063988268) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 864790090139303988) (lf 66524279136309) (lf 66524279136309)) (node (lf 761941) (lf 7674485122781442850828) (lf 761941) (lf 761941)) (node (lf 8389615723) (lf 9002803834970951778346) (lf 8389615723) (lf 8389615723))) (node (node (lf 8191210140627843072142) (lf 123156241842260) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 175926222979120) (lf 8855365002464456196160) (lf 175926222979120) (lf 175926222979120)) (node (lf 7449944167) (lf 129751768203276) (lf 7449944167) (lf 7449944167)) (node (lf 3375389) (lf 104465550524466) (lf 3375389) (lf 3375389))) (node (node (lf 128104984289417) (lf 9297978755151535980574) (lf 128104984289417) (lf 128104984289417)) (node (lf 15772246155) (lf 116011094310920) (lf 15772246155) (lf 15772246155)) (node (lf 13429734148749317144620) (lf 9002803822876323872788) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3375445))) (node (node (node (lf 109962438189188) (lf 878301993499017246) (lf 109962438189188) (lf 109962438189188)) (node (lf 133602945179827) (lf 1080963973643681836) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728711) (lf 720657313366704136) (lf 1728711) (lf 1728711)) (node (lf 112434528969722038816768052) (lf 6567806592340562624548) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 98966046916740) (lf 100066497560630) (lf 98966046916740) (lf 98966046916740)) (node (lf 94300641436780481776877608) (lf 1135006070466052148) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1585320401457348696) (lf 87970325921804) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1711436586065756252) (lf 1062952877561839658) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1466531) (lf 139651063988308) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 9298276011418640646208) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 846773496498749454) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391789) (lf 16375513144) (lf 3391789) (lf 3391789))) (node (node (lf 26941055131661) (lf 9150512888952648220702) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970471896088716) (lf 116009483894820) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8523751535) (lf 1098981673104474132) (lf 8523751535) (lf 8523751535)) (lf 3408225)))) (node (node (node (node (lf 1597579) (lf 3408241) (lf 1597579) (lf 1597579)) (node (lf 7449485327) (lf 900812289283031080) (lf 7449485327) (lf 7449485327)) (node (lf 62127843434569) (lf 14966669354) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946225) (lf 765703206855852070) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5301854223) (lf 98966985670700) (lf 5301854223) (lf 5301854223)) (node (lf 134702859460787) (lf 1008919572671741996) (lf 134702859460787) (lf 134702859460787)) (node (lf 16711885001) (lf 6494019600652427411464) (lf 16711885001) (lf 16711885001)) (node (lf 8523800631) (lf 1098968476816965668) (lf 8523800631) (lf 8523800631))) (node (node (lf 1261056275651919880) (lf 1008911876090257472) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8523358271) (lf 900819986669961270) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 9002776796880513089548) (lf 1892515) (lf 1892515)) (node (lf 140204578889967) (lf 936852088397889584) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1035927981128999074) (lf 9150341752166807830558) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1646665) (lf 1117005965339295822) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 855771900063236116) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375425) (lf 130857453863016) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 10000375941) (lf 10000375941)) (node (lf 401453) (lf 8264961092519480180776) (lf 401453) (lf 401453)) (node (lf 16174948553) (lf 116012436914256) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074417) (lf 103365905481776) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5435940873) (lf 123151745310764) (lf 5435940873) (lf 5435940873)) (node (lf 34638307680295) (lf 1144046255204073516) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728715) (lf 12617580552) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466164312) (lf 8707655927592038826022) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1288081174635470862) (lf 1080973874818842696) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 105565935550622) (lf 9298239977124063477814) (lf 105565935550622) (lf 105565935550622)) (node (lf 7852564517) (lf 9395699724) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 127555160834096) (lf 3547567) (lf 3547567))) (node (node (lf 31339370061833) (lf 7379508364282998194206) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262142083443769480) (lf 1135043453861691476) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 6567806583544469602324) (lf 15906726091) (lf 15906726091)) (lf 3424585))) (node (node (node (lf 73735) (lf 3539327) (lf 73735) (lf 73735)) (node (lf 7583834161) (lf 864790088797028396) (lf 7583834161) (lf 7583834161)) (node (lf 729111) (lf 6493884492663606050824) (lf 729111) (lf 729111)) (node (lf 2007157) (lf 1062953976402378814) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 98966985932852) (lf 1220629) (lf 1220629)) (node (lf 3825655849) (lf 9298023803242437673012) (lf 3825655849) (lf 3825655849)) (node (lf 2072797) (lf 6272559594774731063308) (lf 2072797) (lf 2072797)) (node (lf 1040507) (lf 7010564482205951082538) (lf 1040507) (lf 1040507))) (node (node (lf 15033704606) (lf 131948912214083) (lf 15033704606) (lf 15033704606)) (node (lf 106115557105825) (lf 1008911876090396736) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638257863) (lf 81373390077966) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 104466221613112) (lf 3490077) (lf 3490077))) (node (node (lf 1044931881915957384) (lf 8265006123018195828766) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15906463885) (lf 116007872430092) (lf 15906463885) (lf 15906463885)) (node (lf 16980484331) (lf 7010564470111323176980) (lf 16980484331) (lf 16980484331)) (lf 3490133))) (node (node (node (lf 10403029131) (lf 927848736225869854) (lf 10403029131) (lf 10403029131)) (node (lf 1089970077883973778) (lf 900825483422728236) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2023623) (lf 81372987424776) (lf 2023623) (lf 2023623)) (node (lf 139104664576181) (lf 8707628904894762926116) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 253975) (lf 1008913531129298998) (lf 253975) (lf 253975)) (node (lf 172631513251882) (lf 9298167918430513791028) (lf 172631513251882) (lf 172631513251882)) (node (lf 1013431976714764496) (lf 10738565132) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 139105067245757) (lf 9002866885365735079978) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 88255274378863047984037892) (lf 1135030262339436640) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369576645) (lf 9298086864632337252424) (lf 15369576645) (lf 15369576645)) (node (lf 108807456308923179341512744) (lf 103363622928398) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3277107) (lf 936856487249707076) (lf 3277107) (lf 3277107))) (node (node (lf 59926403964941) (lf 1080950779504394270) (lf 59926403964941) (lf 59926403964941)) (node (lf 100948774286038799349235726) (lf 122606956314666) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523735119) (lf 9002947938064399990804) (lf 8523735119) (lf 8523735119)) (lf 3514795))))) (node (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (node (lf 11068532859376786292772) (lf 9150593953745941037086) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 131405666967695) (lf 1310803) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 130851816718356) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13624500363) (lf 1008913529518686238) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864371) (lf 1116998268757737516) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973385289) (lf 936836692550746120) (lf 5973385289) (lf 5973385289)) (node (lf 1135043461982863588) (lf 7010555471708161441828) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3691241495) (lf 1135014320695902262) (lf 3691241495) (lf 3691241495)) (node (lf 16913006781) (lf 9298276004821570879540) (lf 16913006781) (lf 16913006781)) (node (lf 843877) (lf 846766899294666764) (lf 843877) (lf 843877)) (node (lf 1139548161054703836) (lf 134151828045866) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1026919682362613922) (lf 1144046259834699888) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 5302198343) (lf 1135017065582329928) (lf 5302198343) (lf 5302198343)) (node (lf 132506789404841) (lf 104463134605326) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359031) (lf 13960183888) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3178869) (lf 1409359877) (lf 1409359877)) (node (lf 7449600043) (lf 1144006672784916520) (lf 7449600043) (lf 7449600043)) (node (lf 62128917192777) (lf 950367285326413872) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 792727003643379754) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 113810124955783) (lf 107215269134380) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322458773) (lf 123151745450028) (lf 134702322458773) (lf 134702322458773)) (node (lf 680011) (lf 792708304966385672) (lf 680011) (lf 680011)) (node (lf 16712130743) (lf 12617809956) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671579283) (lf 1080971125838446656) (lf 10671579283) (lf 10671579283)) (node (lf 516127) (lf 9298086854736732602422) (lf 516127) (lf 516127)) (node (lf 1990819) (lf 7010555458514021908492) (lf 1990819) (lf 1990819)) (node (lf 1148555359906676926) (lf 12617908272) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 26940786663461) (lf 864777994169057310) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874309) (lf 9150666037728258162766) (lf 57729796874309) (lf 57729796874309)) (node (lf 8855486620552901755048) (lf 6272631656766815633428) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522881))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 532529) (lf 8265006128515753967656) (lf 532529) (lf 532529)) (node (lf 680003) (lf 950373883335802942) (lf 680003) (lf 680003)) (node (lf 1085498367919587504) (lf 97867272749106) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5436219401) (lf 136352529055788) (lf 5436219401) (lf 5436219401)) (node (lf 1107989974220161190) (lf 8264961099116549947444) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056347) (lf 127552476479496) (lf 2056347) (lf 2056347)) (node (lf 136905708437736) (lf 104464745218086) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88521357582479) (lf 113255335444547) (lf 88521357582479) (lf 88521357582479)) (node (lf 1581121) (lf 900825484228100160) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 1062952875548573708) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 103366038847538) (lf 3522833) (lf 3522833))) (node (node (lf 128104447402149) (lf 9297969747952281223198) (lf 128104447402149) (lf 128104447402149)) (node (lf 7181262859) (lf 9372026976508780085344) (lf 7181262859) (lf 7181262859)) (node (lf 16846250155) (lf 9002776801278559600660) (lf 16846250155) (lf 16846250155)) (lf 3260747))) (node (node (node (lf 4899282953) (lf 756691603313459230) (lf 4899282953) (lf 4899282953)) (node (lf 16107700401) (lf 1135006070465789996) (lf 16107700401) (lf 16107700401)) (node (lf 974871) (lf 6493893499862860808200) (lf 974871) (lf 974871)) (node (lf 68727597867093) (lf 1062977066146562152) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5704687637) (lf 1135006070465789987) (lf 5704687637) (lf 5704687637)) (node (lf 66524816023605) (lf 9298059832039456702516) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843423) (lf 7010429357724455305228) (lf 1843423) (lf 1843423)) (node (lf 16980599019) (lf 1062942977796014122) (lf 16980599019) (lf 16980599019))) (node (node (lf 303139) (lf 136352529055828) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 8855446067257749012544) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 1071944681774759950) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 1062953972912341048) (lf 3473695) (lf 3473695))) (node (node (lf 876587) (lf 900806792530427934) (lf 876587) (lf 876587)) (node (lf 15906611397) (lf 1098994316951322636) (lf 15906611397) (lf 15906611397)) (node (lf 1135039063399416036) (lf 855765297222058004) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3539287)))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 4228259883) (lf 9298239963929923944478) (lf 4228259883) (lf 4228259883)) (node (lf 8781650092566125297862) (lf 1004407181514620964) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144046262788374758) (lf 801730904363253796) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 106501) (lf 1144021518340046878) (lf 106501) (lf 106501)) (node (lf 31339638464533) (lf 109956800512044) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120967257) (lf 846766899026231304) (lf 8120967257) (lf 8120967257)) (node (lf 1135043461982748852) (lf 846774597486788644) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12282224791) (lf 927848738507571264) (lf 12282224791) (lf 12282224791)) (node (lf 532543) (lf 864791189650931766) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 8781397853597086302220) (lf 1925349) (lf 1925349)) (node (lf 1139544861982818492) (lf 97868346441776) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1368103) (lf 756691601769955358) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 9371954905720602493000) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803301) (lf 130851414065166) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309881) (lf 16376103028) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 7449403407) (lf 8264952085320225423400) (lf 7449403407) (lf 7449403407)) (node (lf 14027448521) (lf 14966718512) (lf 14027448521) (lf 14027448521)) (node (lf 13577312605488510795824) (lf 855777398426681386) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113260302033034) (lf 113254932512803) (lf 113260302033034) (lf 113260302033034)) (node (lf 1098977826827436180) (lf 139646433132588) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827037) (lf 96766150443016) (lf 1827037) (lf 1827037)) (node (lf 17114783927) (lf 134151425392676) (lf 17114783927) (lf 17114783927))) (node (node (lf 156136825323532) (lf 1144021520621748288) (lf 156136825323532) (lf 156136825323532)) (node (lf 8523341879) (lf 1135007169977679926) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 96766418878476) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 8781505959779352690736) (lf 3187075) (lf 3187075))) (node (node (lf 57727112241161) (lf 1008893184392396830) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 1080987063388209236) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449976939) (lf 846766899831537684) (lf 7449976939) (lf 7449976939)) (lf 3227973))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (node (lf 3288703017) (lf 9150485872852442087464) (lf 3288703017) (lf 3288703017)) (node (lf 64327135043605) (lf 14161576004) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 104464342564920) (lf 7852679219) (lf 7852679219))) (node (node (lf 1225023082331226120) (lf 138551552344108) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 9076653868811560468630) (lf 9371765743541136310324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389402717) (lf 6124958620587021942796) (lf 8389402717) (lf 8389402717)) (node (lf 136905574121688) (lf 846773498377797674) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 8191075032088930599054) (lf 1135020368882270286) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 175926223028280) (lf 9298059838636526469184) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443547813) (lf 8707718963693170966540) (lf 16443547813) (lf 16443547813)) (node (lf 3473689) (lf 855787295239290930) (lf 3473689) (lf 3473689))) (node (node (lf 97318121808009) (lf 8264961087021922041886) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663115) (lf 9298276037806919712880) (lf 1663115) (lf 1663115)) (node (lf 68727060930667) (lf 846773496901402644) (lf 68727060930667) (lf 68727060930667)) (lf 3457359))) (node (node (node (lf 900812293645844612) (lf 107212987269150) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3691421747) (lf 927841584031383596) (lf 3691421747) (lf 3691421747)) (node (lf 1777863) (lf 7010402333927667777544) (lf 1777863) (lf 1777863)) (node (lf 68727329300565) (lf 15973220462) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10000416900) (lf 900827140072210486) (lf 10000416900) (lf 10000416900)) (node (lf 66524816023593) (lf 1008905279020630068) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843297) (lf 738678309214519308) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 882808892466692138) (lf 2072701) (lf 2072701))) (node (node (lf 1351843) (lf 138551552344148) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 9150666030031676768320) (lf 1614019) (lf 1614019)) (node (lf 66528037642343) (lf 8781397854696597929998) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309861) (lf 15570108472) (lf 3309861) (lf 3309861))) (node (node (lf 128654337392778) (lf 9298059819944828796958) (lf 128654337392778) (lf 128654337392778)) (node (lf 990906280788394124) (lf 116011094409236) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 69826572574823) (lf 9932570644) (lf 69826572574823) (lf 69826572574823)) (lf 3539291)))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 1597575) (lf 1597575)) (node (lf 3288653839) (lf 810740295393443880) (lf 3288653839) (lf 3288653839)) (node (lf 8781650092016033906830) (lf 14966620196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144045712696983758) (lf 1062939682751217700) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 2080497675) (lf 900827139132686376) (lf 2080497675) (lf 2080497675)) (node (lf 11363716797751741530132) (lf 1135017065582231596) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 991321) (lf 7010510420318724866056) (lf 991321) (lf 991321)) (node (lf 8121147447) (lf 97867541135396) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825377289) (lf 107215269298240) (lf 3825377289) (lf 3825377289)) (node (lf 35738356211743) (lf 9298023804341949300790) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925351) (lf 846770197829599244) (lf 1925351) (lf 1925351)) (node (lf 14093884496544365527102) (lf 1062946276330897456) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88859811120682653817520134) (lf 7379454321087469649950) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503843527) (lf 9298276015816687157320) (lf 15503843527) (lf 15503843527)) (node (lf 136904835899561) (lf 801728704534691860) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506491) (lf 134153170223166) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 7379517376979811090472) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 778296) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107217) (lf 1098971778305130538) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3288457229) (lf 13086916652) (lf 3288457229) (lf 3288457229)) (node (lf 34638441930803) (lf 1144037459110920236) (lf 34638441930803) (lf 34638441930803)) (node (lf 1810587) (lf 882808890184990728) (lf 1810587) (lf 1810587)) (node (lf 66528440393785) (lf 93469628776486) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1302559) (lf 109956800512067) (lf 1302559) (lf 1302559)) (node (lf 140200686117047) (lf 9298167919530025418806) (lf 140200686117047) (lf 140200686117047)) (node (lf 7315693637) (lf 97865930522636) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 8560226095687728234544) (lf 3326211) (lf 3326211))) (node (node (lf 31338833158153) (lf 1144001175226777630) (lf 31338833158153) (lf 31338833158153)) (node (lf 7969930299079227113608) (lf 1117024657037197396) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7181262891) (lf 6567788569145960087572) (lf 7181262891) (lf 7181262891)) (lf 3293511))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 7583703085) (lf 9298167911833444024360) (lf 7583703085) (lf 7583703085)) (node (lf 778329) (lf 5239505895649074839560) (lf 778329) (lf 778329)) (node (lf 16577880243) (lf 104466222415934) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 819754099167117364) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558569) (lf 8265006135112823734324) (lf 35737953558569) (lf 35737953558569)) (node (lf 1024093) (lf 8781289767206029213708) (lf 1024093) (lf 1024093)) (node (lf 1024123) (lf 96768432144426) (lf 1024123) (lf 1024123))) (node (node (lf 8191210140077751713934) (lf 123151745450051) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691421873) (lf 9150512907644345892928) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047274535) (lf 134149814779916) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 9003074055346641010738) (lf 3391773) (lf 3391773))) (node (node (lf 792726454291169416) (lf 9371765731446508404766) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027415749) (lf 950340894631034892) (lf 14027415749) (lf 14027415749)) (node (lf 13429788191944845590572) (lf 96766955749396) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3391829))) (node (node (node (lf 1138699) (lf 864780749256523806) (lf 1138699) (lf 1138699)) (node (lf 819754100241744018) (lf 1116992771199516716) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 2023635) (lf 666607515399782408) (lf 2023635) (lf 2023635)) (node (lf 112434676543674628493180980) (lf 765702100364902436) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12080816260) (lf 100061195821110) (lf 12080816260) (lf 12080816260)) (node (lf 4228276267) (lf 1144013269855010868) (lf 4228276267) (lf 4228276267)) (node (lf 1585320401457315920) (lf 103364831576076) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1711436586065690716) (lf 1098981674580869162) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1351717) (lf 1080987068958376032) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 9372062987713613070400) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129453998121) (lf 7674638246268285353998) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457325) (lf 936853188714823742) (lf 3457325) (lf 3457325))) (node (node (lf 59926672416811) (lf 9298086841542593069086) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970472298741900) (lf 122606553661476) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7584211023) (lf 12617678868) (lf 7584211023) (lf 7584211023)) (lf 3440993)))) (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (node (lf 4228210727) (lf 92364614238248) (lf 4228210727) (lf 4228210727)) (node (lf 5436465225) (lf 116010288349232) (lf 5436465225) (lf 5436465225)) (node (lf 62129856913489) (lf 792724804620124198) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 647183) (lf 107214463729708) (lf 647183) (lf 647183)) (node (lf 134702322573477) (lf 1080977167783411756) (lf 134702322573477) (lf 134702322573477)) (node (lf 136354476007624) (lf 765686707202113544) (lf 136354476007624) (lf 136354476007624)) (node (lf 7986798647) (lf 11006312484) (lf 7986798647) (lf 7986798647))) (node (node (lf 1261056277933637652) (lf 1008913531800387648) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 69823350956063) (lf 8855337975369133785142) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990891) (lf 93467883945996) (lf 1990891) (lf 1990891)) (node (lf 140204578889919) (lf 1044938479454978096) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1035920284480454790) (lf 9297915704756752678942) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535120453701) (lf 1135020364117213262) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789159081) (lf 1062937482922655764) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408193) (lf 130857722298476) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 7583703085) (lf 8855256902879259574312) (lf 7583703085) (lf 7583703085)) (node (lf 16175079633) (lf 129756533588076) (lf 16175079633) (lf 16175079633)) (node (lf 132507191877809) (lf 1062946279820984368) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436219407) (lf 123158389325868) (lf 5436219407) (lf 5436219407)) (node (lf 93696104730989123407855638) (lf 1135043453861691436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056403) (lf 7674701293364533772296) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466033208) (lf 96768163708966) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10551960982613777367054) (lf 1117002671837872200) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139650863194294) (lf 9372026953419035902006) (lf 139650863194294) (lf 139650863194294)) (node (lf 15906709733) (lf 855787292689154060) (lf 15906709733) (lf 15906709733)) (node (lf 3375377) (lf 8781713125362212110384) (lf 3375377) (lf 3375377))) (node (node (lf 57727649128457) (lf 7600869293167915466782) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443753096) (lf 1144050653250650196) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 765693304271880212) (lf 15906726059) (lf 15906726059)) (lf 3457353))) (node (node (node (lf 73733) (lf 107212987195422) (lf 73733) (lf 73733)) (node (lf 132504104607913) (lf 98961684070444) (lf 132504104607913) (lf 132504104607913)) (node (lf 680007) (lf 846753704886501384) (lf 680007) (lf 680007)) (node (lf 68727597867123) (lf 12751994942) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 172051) (lf 107214463991860) (lf 172051) (lf 172051)) (node (lf 66524279136297) (lf 9371810779537410097204) (lf 66524279136297) (lf 66524279136297)) (node (lf 794719) (lf 6493920523659648335884) (lf 794719) (lf 794719)) (node (lf 1007731) (lf 8707664936990316838954) (lf 1007731) (lf 1007731))) (node (node (lf 123158188531870) (lf 131954482479188) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115624304816) (lf 1080969471202066496) (lf 106115624304816) (lf 106115624304816)) (node (lf 15638257831) (lf 747685508603494414) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 130854501072952) (lf 3522845) (lf 3522845))) (node (node (lf 1044931881915941000) (lf 8855301933377975222302) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14832771269) (lf 122604942196748) (lf 14832771269) (lf 14832771269)) (node (lf 139104396091621) (lf 8707664924895688933396) (lf 139104396091621) (lf 139104396091621)) (lf 3539285))) (node (node (node (lf 11476770955) (lf 86867056025630) (lf 11476770955) (lf 11476770955)) (node (lf 1089971177395601554) (lf 927847081589604396) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023575) (lf 765699906710355976) (lf 2023575) (lf 2023575)) (node (lf 139104933028069) (lf 93469494558756) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 188423) (lf 1080963973643681827) (lf 188423) (lf 188423)) (node (lf 1414197357364789290) (lf 9371954894725486215220) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 8302034753247350751392) (lf 6272631652368769122316) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 139105067180221) (lf 104465013653546) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88255274414894044026257412) (lf 1135030264486920288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490495621) (lf 9371873840927309676616) (lf 13490495621) (lf 13490495621)) (node (lf 108807751456828358694338600) (lf 1071934784022183950) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309875) (lf 1044942878306795588) (lf 3309875) (lf 3309875))) (node (node (lf 26941055082509) (lf 1116979577060229150) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 122607358967856) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735787) (lf 114359142055956) (lf 140203907735787) (lf 140203907735787)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p30861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43d635286a10a5543ce7dc907ea1e31b7418c50ef88d21d2442987e0a1ab0c7486a507590a643ba18cc31920ea4202819d03310a143be3ce834ca1db091c72250d589c6134486a50eb8fea211c3ab90df026143a6303840ea1cf13ac19c8151098e1c92846c4df09e61fcc42980fd064e423284ed09d0ec143962038610a1c71bac374852aa1c3112c374865aa1bf039450f50dd8f4a410c09e50db8a7e179a86cc7fd0ff5433e83d86a3219e1b2286bc3031e4d4356248909309e9434e07290d189aa04c2867c49b219b287c8608a20a19704c4864d03d0e95431e07e902d027543167e0811ea18313347d487f5108e1d5c86050c381fa41b2860c0e5026101d61838e5a80e701cc0038074a17f136c38550bd848e0d42824c58f209142ee3b088530f3a0d4285cc4e5013604fa85bc56d0d9942d60738452a167197485250b18cf61a0c29550a38d4613ac33c867f0dc6428a857c4e5064e04ea856c0e5209f111482750ab8d9a150434650a98ed20be43fe8796a14f1fd44238845214b1b5c37a50a38e4642862ff86030a55427e16982bea12f138c84b509d90a61fca82bc4e320ad426e27683352133043c0a8509789ea1fcc42990578ec2214482b505989ae416282ec48b088a417284ad05b08a5424e1a790918ff61ff43d2508f823e1d24429908d8ec204ea845c49d0b361b32844c7f3210f214c4285085816a04ba841c4dd0bc61c32840c4e30d3a0c6438a507f89c61a741988714a0fb0ccc09d5059863e416283dd051143d41e624884f4a0ef1c5483ac85110a61e741a750738bea1c5a829c4e720a541c61c883bc9f9b3f3437a506f908e2112836c4e5062204ea835c84920ca114a834c7dd0ffa213437a50678dea3f347d45065906e1f62831c445090a114c2c18fa8a0c3138c369902f0e2a211482fc84710a94176229811f20b71f5c423874aa0b3138c369902f108a211c3b1885520af04ec2338714a0ab1f5c4238762a0a7126c81d505189aa111432e848b01ca413e22987d9106e1d64098504d8ab21c8a825c6f509ea3f367e68844a0931a8c27585850a561bac2ff8722a08f197437a50458cf219fc29550438ffa1da2820c6a70d9140fe7e78130a07b211c3ab503b89b6140281cc47f0d9140de3fd87fd107540d63b0903390a61e72818c4eb0d461c92817c6d30de940b609887612057214c3aa43d587aa1322814c12902a1409e17884970245409603f8614a04715a42b38480a0431714307501f8d5e1c9280ec83b20371ff43a841ef82e607ba80cc5bf03df01fc0f750018abe400280bc5650c1d405604284c8a02712742404ff38aca17147f981a2a02316fc0f542a182ea0a82807c55f03963fda806c46f08e23f92805c5590c1d0a8606c82a11fd940263539007893a16843655005810607b2417c5af0bad0dee1b4837a8f671fc43d943eb87ba0fac264482d81b21ce601e80ec86f30da422783788d9f1ce441646c78d8e11c4367480d905e2032801c5b90bcd400602881a29fff147c307472d8e5a00127fec54b0bcd3fee2e384c89ff320bc40a482b8e0a1bfc7d1477b86d214ec227837a87cf05bc02182a303190f6e1f383db09911d4e41f877a8e7b1cf43a947b189860fca384c709096a1c3a3d5c05709011cce2ac85a68e5f0354327816d0f561ec439787330ef620ac13982e10ce93fde028819e8efb066c0ce80110ef931c60b78c709fd705bc7f548198e7220623b9c83f0ee5201e40885d48b7b142c39c880680a70dc4029840d0ac60e6a2ddc5bb0b7a132213dc16f0a9e194c0c6800b04f53fd60e1816f1fee0624286850f1fe93fde0038009033e1df628b81ec877f1ccc3be41ad86de01142a88382800705b40d682b9077e000c1394ff5833e3fce00881ec87ef11cc16643f187ee12cc1f84ff1879e0fca7f7c16f008a15440c4476d902a1726417876c810f172404381ee9fdb194c13e4c718a9e194c13e800b0319200e1108c708e631cc4401850a9fd709dc13c800b0a220632651c73f192b214c3b040b18ab2168a057c0af002202c2649cc951926327410a8ca2992b3fac64b820f19293fae10f820d19553fa67f48feb194608446374feb8436083c6324fe99956319c1128c9c9fcf020c0f8c5bf03e13f9627384fb0e46130c20745ab90461efa2d4c5ab0a1a16a27f1c24b047a2a127f0c4e7093614027efc4e708620f2c2084fdd80fe024a7edc5c703d91ace2e1860c8cab120426486550a561bac3594fb59f6a055c7ecc12900450efe2ab819687730efc23783b88b87170c2e084c88b071fd42c0c8470fad141e2c185070b013f5e26a84511fab04bc7e9c7d9106e1d627e8c4d1025e13cc7e7c7571f9b211c3fa47d189d6120438f84c88e771cec3e84fcb89d20e441e5842f08213f261c884e7086a10427e3c4e70876136427e4fc587960fb27e1c65904f918562e281f08c27185428b86129f831d8442987489f7f1abc1a14fbd89ca1b7409e8fbb8e2a3ee63b487fd10b53ede04281ee9f6b042409381569f6715042d142e785ce0d3a7d8c5dd1f5f179429544a189ca12827d6c26f057d3eae24b82e10d7d128618b8fa688af111422b84a108a53ea626f8485099a13d258acfa9162a0b4c56d4fa985ca0b645654fa7820e04ea7d2c4df085a124427b44f1892213c27d1c07d010213220bec16702f9) (ReplayFast.packedGroup 6 0x1ea43a3519580ea01cc0308caea32743dc3a147cb90a61f2a8c8c6810e15096603a82591e31329e03a807300c2329a8c7cfa3231700d404941f189c61a4c8c5412582e607c208dc12508ba046a84ac65d0d02297454080e3088a135424590950249463626d85750af22a145108a7ca31717d43188719210e206a8c4c69d230f04048c2c19122860b0c89b879ca3071294098518181d62a9a8bfc11f22fb43dc3d044cb88462a6a177c2ef099545e6222848901d619b426a845280cb15e42498065070e107c1d751758082024a8b5c7ff0f4e0d528a1c241062a0d2a265c4df143a1fec3fe87a5099520864118820a07311cc81c512389ba178c38346a58d4a161436250cd820243ea85ac4dd0e0d423e32e90b51501289e32e868114d22abc071905c944b122c89847878d3a0cbc0c8810109220b0c3c388530e92288e08f8a1f81ca2a024c7c4dd0e19132e120835480eb132c5118a1f219a450c0ac898f01fa01d451284d71436448c5134a1b8dae285e349916a80eb433450f914302b2263c27280fd0996288c24b8a1b06b201d41809153142e289c17580e30656423a8b4c31105e245e250dd0cd143e01d48b48a271436056419b9153131e289407e84d7224742bc3b088531086448a50dca1b0996288c1789175131e45ee188917981fa45de1a7903520d945d650d830f22d2289c03a833b1ef5455618884e5048e026c86e835085cf0b9c8aa9173a0de1e7a8b8c4d701c6447c864811ea2d3433450f84cb14461a4c8b48159131e45be07e916d8dba45ae1958fbb89c63eea8acc49722b145a650d84cb1446459e27186dd05e2453a8b2c49709ae1114072866708a644f689e86bea0ef138c83b5151888a03948a851638cd2412a8b0c48f09be134427a87f310a6214434986dd22bf0ca438a515d8ae60eba8adc3cb099144a626f84cf0da644a2378c4d30de1456608f901d0d7d287e2658a2322b228948a08a1ea2b3396c86684e72286132c511903b0602120c50b8a1f058f03ac26a866d209d0b16162847f058d455e3ae87fd10991bc63698693088a122433386f0a2ab1b5c33486f4a0ff41fc35e4fbb9f7604ea8a9c6af2265448e2658a2300ea1abc19b9123226713ac8995123944a1b5c89151518cce114a8a0c4d72281453e349831320ed453609d914ba06a0d4a8a1ca1b0996288c1788a1f09aa039409891430ead452620380aea287211c3cf9142a28f40cc1a8514589be28743fd87fd0f4a0bc48a1c30f069d45062448667215944fe0608132a13312dc25790988de3114c3eb87dd108e1ff44198855109a1af4389861b0de144f62c08832a0c31a4c830504b89be123c267904aa2770afc3c4c2f90f1244e64238792a26f214c3c3513590661afa87fc8530fc211a286fc6a90d5a14aa510c4e70882126427e47a78f521e9a50cc8590f9f208c3e74075943201d487f8a2121be263a892c66720b9437e2658a2305c2125c08384e521be4492510c4cb1446056451084df02020b8486f90faa2671b8c392512f80c6048a87fca190996288c50d82db21fe286a03aca190996288c03a898f09ca041c8978483143e0b840729125823e44943a4513181ca047a897d12f144241f6273907ca1e7139419890f2a25f13942658a23091e134427a87f3224b214c3b0832d865a3e9a7d6c60707220f2c2074c018d2e0b547d64a1d891e134427a47518be618aa03ac4cb1446286403a8483224a288424c8a1d143e0404170844509aa039408f874b108e1f5c2288a190202132c51182e1023e1d443fe883b0e92214c3f08697180211a41d086c2a24b2864241847308e2132c51184d1224a44b48738a26a25b137c34b86dd064a44a638a908909e9449626884df1432132c5118a1b05b644a203ac075224a289c19c8a190642397a03ac4ed225a288481d8074a25b28642658a23143644ae16d84df091e1344894c4f50ff61ff43d29127861a0d3a892c4ed1432449c510903b144a1b4c892885310a243f2892c4ed2076289426b84cb224a288a893c4e30996288c24784d109ea1fcc4298851065e138c2658a230d2e1b7438a51259086448e37a8667143d448613782f8a203124c2b986c2a1d7138c1999072a19f157c2d3507f88c60eba83dc4d90ed310fc27e44cba19e289c27184cb20f644048758a2109361b243538a1902b2263c1988fa70ed21ff442d86dd20fd44562c791150a55447e0718130a23b0ebc88dc4650239132e2658a212233139c24d907d89b21402265c4cb131e03f48678a2709c6134483c87f310a61d8483e511780c60472265d07b09da43ac510849b0a021b2450f84cb01ca04c43ab884710aa445a87ec4e30d3a43f288bd0cf144e138c34886a714321b7487e51158bb21b9c38350578a8a061a815c6d3065604c48159056a1e71b4c8798fa6a227123421484f2a223214442987550261443e2689078a21b1b74881510b84da0b22884c31f09c617d412483510f3a214c3b088510276119c38c51078bea18c2881c31309c6440a882d07901fa1ffc09d876b8f521daa881c7f30ff6214c3fe879110a21e9417d871704260d42880ca1b219e289c83d90eb1442126c36486a7220143ae8678a2709c613448759078a2032864878c2d921e143fe13082471e3143f619787148f1720dc3c550fb89a2124483c811f21f31fdc87bc8370e99)) (q (ReplayFast.packedGroup 6 0x41ae22284d720d544c632e86c6a0f7139c83d474d94fa2a0c03a806701ca137c243844521fa019454484d720f21fd43fb8847106e1f5c3a684530236197416e911da08229aa835c6f501d641aa887c6c90d9a19ec824510389be443a87eca8700ca2a2486ed1411501435624b84d722a1423e24b82f300ce15e4847476190a61d84196507589ae469227ac4df09e9415e333904b8dae412a75cc0fd1435329e1949128908b0f2c171c4d908620fb212cc847108a1bd209dc4e501fa04ea032c07500ca0b8c176826b04b12f4e0728aa89543109c3184a8d82de415a456c30f06a122ae5118aae913b40cc1a642ef8dce1b9429542e380ca01d4176807500ca0b8c24182ef093a126c87e889d0dc611c423687230c0e40c418584d11156407c546806714462a6c4d6841b211922ae17782e30906019424d8075093a43f4268889d0dc611c423687230bfe180c4568aa117a622ac03a8483093a1b8c238846d0e4613442ff8603115a2a840ce8a270d8e1274456847108da1c8c235863d2092196c14d8299194e29c412081911d71329e0728a231b5a06cc6e647bd906e1ef25e9c303144d2a8632e9045215a22ca513d19b0d8d22761768ca68ed343e408d42e380ca0bbc3b48075144e1b8c35184eb0e460b8c36486810cf219fc44e889f2141289e17787690d462f4c51348ab91662a8445548ad916e2a844564a2786063d8a3b4c2ef00ca01d43b4859b212a0bb45138ab720ea29cc3538c830d8a29848c08aa7091646aa83ac3132311289e176859b09a24354248907514f60c3451350758d4e320c83a86c4944f166c0808a270d8a1a448c2476980ca01d41768ca700ca01d487e90dd09b613b43b450fd85da2a440338a23154d425e3a688370f420d3a653d0d5194d41d68d38a68951b2a3c54689a909aa039427090c68ebf1ea43af4ca795322abc550c0671447135407288a7a196046a177c06500ea0bb4653909515421b8c1778ab320ea407c84b42ef95421b8c17684df05de124445391c313660c4451148a78dc6407c53b88a702021e8441b874d22622aaa550d09505da43f455b8aa1156543f617690fd1582098e2488262a1fb134426f8a1d15421fd442387570262039455750dd89b646da653c07500ca0bb403a824104c2329a84bca73061e1a5c8c3508fa366048a83ad095135e0c4437184eb211e4702511ca230ec2090483a509589b62882847c4e50c0e2a7412080a321b938f633e868521412a8627186dd229d214642984e310a21c5252ec4e72075288e4d991c51541229e53b82d72285098e26884df0dba440c27a4245a06e1b0a032c065048a2a0c24d8fc704c6091454184e700ca126c26d807514fa019c45386e30d461c8c5118681212a0ba452e4a238e0e1b1429f8732914f01d453e8065048a2a0c54588a709aa2a02453c0670936229c5358c8314ba447c17480e30eb243dc08d48a7892a0b740808a230e921e1e42988510fc1098e03282451506126c26d84e70ed10916032807509be13442488787150a091424e8a8114fa039403384270aee13c43fb88370f7a1d3488e424580ea01943c38a85114e2a2c37184ef211e29ac80f8c8302be098c18182451c79423e24884d109be0b740808a230e9a20dc3fb842d09e1229e26f910f0fe6229642988510fb31b743fd47878f0e2a2c27586e30d461c8c3038a7f0fb212745408a7d083641ca3ecc6a3114e229485186c88f0f12443c38a6b0fb212745408a7d088a03948398419083629fc1e584dd0bc60fb41f9837501123f5a839c0e509a2417e26f903f09e13f962f187088fb31a9c24884d11906297488f82e901c61d5c3ac8847106e1d2c3ec811b211e019c362859b14f9320e3538bd38d021b223c3c2dd0f0d2f4642988510ff70ca427190728fc31b7487e47938d3a11448af905f0f251efe26885a98dba0cac84b845d08b63eea228c6dd064a4482032c075150e0bcc3fd8a83231a0194542826b0b52096c24c8ca680cb01d454387fb1506136c27382f3092e288453e806708a22a2c3719197134e407c53580730d2e04045e98bd11446320c3a4874f10a6208c3f087bf08d246b4032838509fa29fc23886071fc9114603a8a870ff62a0c26d84e30dba01d45108a7d00ce0bcc24b843f1502111426a80e502361d243a58853108e1fa43ab87d7095a04bc22883c101120dd41f747fb892e458454587fb238e2a123fdc4df05e6125c2ba910f0ff61fdc3fe883710761d3436184671445471e37184d109ba178c383865d215a2a028e2c0a30279470e275860723831c8c39386af067946fe34b86c2a37b1fd442387570265407e276833b203d457e36e84e322bd46ee2228450a373038c26a866d20b946de273815b0a0146d626a80e520b94536272914ca367119c36151b1a07a1e7a86ed0dd0695465e24b91970e96211c3ab90d3150146be1c383ae9e2b1f2c39f45a980ea2a1412d826b1e2a3f1c2d451ad944210e453e806514fd46ae32e8aa7209f135482751a98d02297a8d3c65d155e4696075904ea3471a8c36451a181d604c2847d08f088a2a0239ac0050fe21cd28cfc4d1220b1394882461582e618528cec0fd023d466e31a8708a33301840914fa789ca0cc47d34fad8832108c7d68a7ea32f03f41798a22865b139419650e9872243a23a0d03d0e811f763fe87dc8e8f) (ReplayFast.packedGroup 6 0x19742c087072376130c1ba83eca46b130c1f9923387da01041c1523189b613f4237909514fa107c53f85e307963f7c1f983ed00f645d227bca8509ee05948e890dca45f00f4049522d8d5609d432d522b89561c4a8c2c0e509aa111424b810105c228943a4874b203643fc2c0883b070a46ec8df8375230913de53e842b09ed48a664a8fa6a44f16ac1d7515985d619b40739158a1bb059486e8a88a44b43bc08e46018c02103a86ec4d923fa4374543522389b22882910c6930e25487e90f8a80a03b41fc80e91bea43f15cc24a80e521aa453e2c0914ea43b00dc036521ba1aa1f7c3af874ca433006407652178e7a217290ac03507dd484e0418614a4231d9409c520f892215cc1d883af08ca118c08e844f0d79483636e920b8d261c52904c5fd0e3146fe17091bea40f04041698122a0ff040417081229e77199c2b9907e89ef099c27b8f3aa40b092c06752038a8e179a900c09f14fd47c68f887d4a3ff039432e904ea3fb126c27e50afa15e04728fdc4d701ca3f567ea90d4a3f303f43d451f781ca46ea8fac6ff099147ce26884f50fe647c664a87a8a3df1c4c8f6c4670239209684484f48e771cec41251eb89a204c28aec38722b947a60848022a3cf045c72a51e58da61c528f1c323217147861e5840ea3bf02541c384008d1f136c28146898d1e144434451358916199c269845320ba16042339134a3bb1b741918fbaa3b71334333858389e6160c22951d98aca068a8ebc7350fcd475609d904310b617d438c438f8bd60e3c3f351d38d5e1c928e8c4db093213f2857c749192a42ba8d9d0f70fc6125c8d98a24a39f125c07290d5239b416c08e512d8cba3eaa88ac0450aa20632889c49708a943ee3718722a1d7071c16550e989a2471a833c5a120ce0ef2863c5a10d8d0cbe2fa832f0e3142b68e183aea11b12742d083bb20cf11f4365506381fa42ba815c4d909f9404636990ea9fe70e441da4135a07a04d2278c2dd09e13f8e2c291148273138409c4fd7899e419a7e8c4d720553ef626f90fa9f6b13948634a1d89aa42b2397c2870e5d214e2768fb4908f11147eb484189be3f4241fc491211920de2669062906b123c896482989ae447a411c32b1f79204e21b90e8900b137c889480189ae40ba3fec4df14391fc60b890108efb05cc3be47ef82e640421bdc53706f51fb60b98ff289ef091c7f1413d89ca04f222ac4df09ed09ce0b6827286ef0da41bb417b888a11520b3c16702f505fe0b3817e87fb13841fe4453888a114a38ac4e30e291ea62728138827f139409f471789c61c5a389c4e30e251c6e271871a88071384201440189c210021fdc4e107f50ffe27083fe8f331ea43cc47858f521e123f2c7fd0fc91f163fe87c48ebb1ff43ae47c18ffa1f023f5c84110511eb642087ac8fd32104409477790461dda3a2c8230e891f1e41b87c68fc720dc41a4783906e1e0a3e4c8470f911dd642387748f37214c3f1479190a61e423bcc8530ef11cde3cd87368f6b1e6c3da438f8fe20e3a285c83f0a151cb641f872c8a17200428547e7900a142a256c7ef09591f963f684ac8fc71fa425647c98fd612b2234c7e708d11f1e3f184688f8b1f9423443c98f8e0f223dbc7c507911cde3e483c8871f1edc1c740058e6e00128e5c69322d9065e2ab8169032d472608390b8a38f1244279c4df09e5413600c827c8e33138c38c4fab8d2e3eaa81dc4eb209940a62769028a04b13ac81d477b80661dea800c171200140160b990049fef05c47fb4fed82e640927f3c1731fcd31c60ba8fec853f0a7c638427b853e09ea7edc1731fb53f0e0ba8fc2831b05bc0c6418b82de062a1c1c36f0705196e225865a9f6f05cc7db418782de061a0c4c16f031106160b78184834305c40d041a382e2068a0f4c17303d1140e27385028a03139c28044ff89ce13fa27ec4e709f9067e0b8819e833b05c40ce419b82e2066a208c4e908211416273850487370dc41cd41eb82e607aa0f6c17303d9104e2748412881f13a4207441589d2105220bc4e9082d1cae275872a8e4713ac391472789d61c9a13ec17504f909fe0ba827e84ef05d413b427982ea09e20aac4ed02a9053e276814e82a313b40a8415389da054a392c4eb0e491ca62758728a23b126488e50318dc640c28e2c33722a5438635490e0a03305cc80c500f82e2403a043c173010d3f1e24c8fc6a38715b436351c18d921b1c35286a1222946b637586e90c06412485886c6a3570224068415789da055a7d6c4eb1f590e4e1c98480a34f004c07944f18202124426f812321f213c28d2c3cb07e5466e01a806aa32f0404161504d8d5a41328cac6930d2e2a2c535918d8dc6407a2ecc5d921bd1c3e2ef86850e1d46262748391090143f619791289d330a4c14a8e98a0f344e43b147d7878202241f9426ba1fa09ac83c87d6a30f113c615506b8ce241aa8c2c56d0769447627384d9087613fa83cc49d1f8d1f5e87e826b093a2a0422280651512135c03a8a8309be121407290790fea211c3eb84530cba4474866c4df05ba43327fcc4d72149096e12d86308f5f17547fc87ae84d72a0487e80651512135c135849b1506039426f907923031fd43abc8470eae1d3626b813084d72a043a6907b04d5454604483ee84d72a1403a826b04b646528a7c7bb0e960474232914388560eba83ac67120e9))) (q (q (ReplayFast.packedGroup 6 0x1b1c25a84c30ab20fd495fc54324d94aee1918a70884f499c13580e52576109c95f80e5233e440c3fa903d06664af2213c6a701fa039419b87250e521ba421388bf11762ad4855874d08e6127450e8759059a2a4432e90f70aca1b1c08e926d0b2e019c03a44278d4e0cdc39286e909aa4b0446588cf2156127454b8427107d4b0607292b8a57f2ad47e88ab6a57b1d3456152bb81ca4ad45398a7925731d3495bcfcf22054ad607284d525670c8c7da52b1865a32543f99102a3c7478c3a452afa4721002956c2d320b94aae180868106be4a969528708944f1b8c85186a320621c8c1ac8a26a15b1fd43fb85810f7a43dc85652a98b0243dc3f9811d23760ea494b52a785a6047a8ccc2f323314a9632186c6a5470dcc26452a18a9e1a1a6c3c3271b0d4a7e12f835ea53b0e84360529b8ffe1d1c0675299866642e294bc4cd09e54a56303840ea52742747d45291992a4932947d07f24f71d843a448238d26208a33fc69d23b919e637186a320621c8c1ac91a30d9a1c3433f86790ab249ea855c6af251642ac8d150fd8d3a43f2946c0fd061642e2945c6a723460cdc36687250e521a0c944c55921c5483e216920ea03b018c2b9901ca50f1c9439491a30d9a1bac37485590a8214aa942c11d00c62a5a8f1cc9523c54a0e8718722a50344cc1ad824b1e3149fe01f818c8b331a4c8af458d8b1a1664295527d8a8e49ee2dc852aa4f31f9c3d98376a4ef1abc305926ca4eb168436644f780b6045c27b908ca4e71fdc87b87f3226e040408f812301ba016c15681dd04da063c16052718fe649be64a9062a4db0cdc8718724a4d70624003819ea4d306cc78c52678916124455344f1955a29c45538061099e13c279acf35089e375a932c60b0c1214aa92fc7230e4a17a4185925f0801498e3e0884c87370e6c24052618dae1e6a92fc7d30ed604f23ccc799109d49761e783f4a4b7436427a525980f6024a92bc391081d49561778706a4a743648e345d98bbe1762913c09d027945461c1854907e5443e02881a29f8b10cc7e248078a16201a82fc5b10f353cee35186cc95171a8c8874a898dc62a1e3518722950b100405d863095031cdc0024a6b8b2e14aa4d3c7bd0fc63cea27bc375237509ae27b826b134e29ac54484db14ff10fc2814a6b94d62a0253ec04d03b129ae072905f24362a1a4d3c26b09ee2a144d3842b223a29f24d3d227150a2a0492a8a7d24a6039403184f704d6414c543857309aa136c4d3811d0e961d3c81e85810b5646ec1d78375070e29fc0978431079645424d3c06309ee09ac8298a8724a615cc80e8a6b08ca119c07e83af134e1ee4843915f231a2a2a92ac4f7223a09aa913ca8515122a0427b826b223a29f424a806320be2a1c86a8573239e1f6c2329226a0bf13dc88c826b84d62a027d6c47d082d2a0e32e8ff884d72a0c7d6905f04d61064214842314fa29fc3a1c5e309ba3f2c1e583f307da01ec1bf809284d71d0c54380e509a2124487487f50fee16043de90f708a646ec1358a7d00c6495408d426b86ea43a43fb90f709ee09ac2cf925702361aec735525784d6167c02d87c3887a0ee23a1c0e509a209ac2ce87c30e861fdc87488050832108c53e8a7f093a178c26e83911f960f2c32683f3077a025411b808900b6032282fc0e515061344542842d20bd483e031920ea48b04041708a24a3b70cec0a84fad81ca2a0c26884911512476c7d690e90fea16049228452a3b72a240728a8309a212441358a85085a43a48ed87f50fee2a1c2c087bd21ee114c32e90c714fa018c1d8856d0f85495635d83b0a4a713dc24884971506414c54352518ab21842927c09d104544f689e8452a49b0cac09d47c589c6040434e87c510b61c4a7d6c419099e10a42118a7d14fe3eb41c883cb1516103c36985e909ea1fcc84383290e2d492e1fd8a190e25492607e809d023a484687b9210a48f11fc0a8524584d619743338a87247f1674363511b870e027488d9210a39b4734229511b8f7a0eba1d8c3b1075e113c88d475189a6039c338845289ef13dc3a8843f02c9487e08786af06760b2290bc4c307e9480601d806ca32b02241fa514f8d5e0cec3954a1fa42e28923e1c48b20ca44c42294751a43e13dc0b284f9150a106421d843114fa29fc0318495070e287c5438573075e1ee43dd87c30f7a325484385810e7a207c92089a71502465483f8a6b01ca1354229865d24021c1c80f85cd0ea22a2a50fca8102ca287c27b843b14fa10c453f838709c212540318445229e1a443538a6b020248928a7c16509aa287c27b843b14fa018c27d914f150948ee025806ca43f48ec53e8063247e2a1c542921f1511490e3698d5b8d26356a920c0fd0273027409c523fa47e2a028d3d1a700d948fe91d8a7d02ca13dc2188a7f070e138450f8a8909ae125403184fb150a111491f8a8b0da617cc8a786910d4e1c4c535885702021f1a8a7c4950d921b3432e856d229e114a91fc165247629f424a84f709f61a8c50e923d8cba1b2291dc4f70876059291cc7cf0ecd48c617784c8a4031b443718d5b151542b6229811d0cba119485650dd85d6047c23386be9ab717cc38944f782ca437427b923109b613f4237909514fa018c2f18cc51ab600ec01a83f09ab72a04072806d0026012c0778fdf2402356a91bc49702020b8483f905d0e96) (ReplayFast.packedGroup 6 0x29e2213c4d91f8e13f454c843100c64924552409984d6499c04c8427154e134427a87f3210e17bc53891c50fb22aba2f7d267154e13442f78aab09ea1fdc3f1810105c23eac34b91bf1f7a19742b6857501c601d452f830124e60d6c3b0c3211ed11cc63b087548bdf2a9c26892670c3213d43f987f5210e40f42f78aaf0e621a9c3df911f135a46a452f8335021e1b1c3648301059a12742eb4731955e1f8453845ef8d6e447c8d4442784d6026439891c5084e135493380e50f1a22e445e8ab3156e1a4c41787d910aa40f42c084530cc219ac35d838f08ca03ec07f81150bd6138c26a812f1162023c61b87b9228517ae27184d52376211c3ea87df011e1d7c466438f81ca17ac36e8445023a0174031838f0eaa43421c7c4e3210e43fc38985f30bde0e3a417c69301ca135489e869309c622f445c80e509aa198433585eb023e046c07d80ff00be018c40b812f119a30dc3ea91ba902f1b745e887548bd71b7427184d5088a1d243a590870f3640f438985eb025d1e3613592670e6202648e286ef0f1a13540728fa90fea160422991bb0a7622a435d88171f521fe4410842d1169205e26a80e51f521fd42c08453237614ec3fc88210fee43dc3de87e3207a10b4907812f011e0ddc3d98817105e030408e80fb01fe2342417c633105e18c2454cfa90fea1fdc87b903d0fe6137c0728fbd023646cc23380fb01fe016c015856d0ae60dd484384d511a21b744588713115217cc1dc842f115d23461b488d1025e30de04587b586ee1ed4002478d81ca499c26a8fa90fea16048dd8369207a09ac2138731013247145608c370f1a447c532478d918a13540728fa90fea160422991bb0a761fdc87b903d0fe6137c15a8281025e023c17a811d08ce03ec07f88b085eb018403182f506ee1eb43c64c37a38a2b044628fa90fee43dc3fa903d0fe6137c0728fbd0236119c07d80ff00be2332540c03f0125232607e91ca91630da484384d5088a1b74097879b0e2600bc4644731884e02649338731116122d612591068f6f01a4011473184d643045398ab3248a1d2480d9087107646fc2b98a910e621f8455b473185c230dc08080e509aa417432e869722b2298418092450e9e2084371833925021c9c23885e9230a106445a45eb811617cc2f785eb0e621eda466d08709aa111436e812f0f361c4c464c08b0be617ac54048b58e120d7c2e682370c5d22c686089af14e62acc420d27b24891f9e560924514f51d5e34086c68d6f40c41ac86e30b7b1374385442784d6026426a92670c32109c35385bd066a043c16482cd0f1e3ea407286b708a61f7c3af87570d02447c53047578d8e1b24704849d01b2175c18080f08d6f039435384d50cba1b1c364856d093a2a44215806302621d643de90f70761175e2af870906be14fc0e585a68b7b09ac21390c1135e03948e28ab709aa0cac7da4427884e430453980e509e22adc2dac4d522221f82278c3392061109e26a90c1135e29cc07292b28133499c135842709e216d445888b5155a2a9c4d68aab09ae13d43f987f50fee1ffc3c8903d20de1f8c87b8747085a175c19a810f20961d3436b81330dee197c33280e101be022c2e786b701321abc6538aae813322d445882c904da0bf417c80990b7a15bc3618117049608940674099800a017404c92048d6f119c35b8695024618ae2de805d000917c6071866921b9175e5539267155a135c27a87f721ee1f8c3fa906f207a22d44588a7102020b847d591bf20fe047c32f86650ade009c02e80df0dae04cc37b808b0b9e475a2dad2bf25861354222826b09be3ea43f987f50fee1fe4843903d0b021f8c3de90f710421d5c46488cd157e26d4072833508a646ec330866b085a483c420808f06ee1ecc2eb92bd0d261b74389879b0b6a17bc3f345d7902e1abc2f886d10dc21cac3f385d70bd215bc31545f1902e1e6c12585f10c5e16c42eb45f18b6a17c43f352bfa1822ad45398ab30ff7039495d478f8fea13de81e90d289e3109c30c826b09ee22dc4598aad154e26b426b91030fe61fd4843906f09e21b5c7fc86f70cba17343c787fb155d13c6553842d22061fd483787f3210e2ab445988b714e213c403a87e11ff22abc32e86a306721ca439286c70dd61ba42ac8a6aa01343f4557478f866a1a9c08782cd0e5240243638565257d13de213926704d613dc3c789af156a039426a86190e9a1b5c50e87550eb21d7432e908720ca21348dd86f706ea173480487fb156d402608783350d4e1ca480f91a3096a130c263849d07da055c20384428f1f0ad407284d50d6a440c3fa87f7207a16043de90f708a646ec32e83690a764b04464842d2012046c08e80fb01fe447c097808f0116001439a87b50f1e0ddc17a857707614026030806300ea402454b475781ca1d5a962c0e5207a4b1227bd26709ee4b3655a92cb94e6040407284d50e9a28743ac865d21ee4194512811d23760b7402d806306ea01d48468a9089ef039426a91030fea1fdc2c090f708a619749608a79020243347de811d00ea018c27b8a96a58b1d344da4427884e4b14964caa7258f0c9c8cf52c5a1824b0e55a9141156540fe81f91029ffb16fc7fe52bb85c244d2213c26b084e22dc4598aad154e135c8cf910306161fd481e906f25761a9c3df86d71ff204cc37b8aaf0cba02242e687250e52)) (q (ReplayFast.packedGroup 6 0xb742dec061114d0e3e13a9267013209ac1c785bd0d6e47148608ab68d6f039426a90c1117e22ec5398ab3156e04041708697248a1b8c82e87490cba19b489b8a6106021c242ef85d922661c8c18590a1057e09b4870467fa1ee1fdc7d445bd84d602649338275071e430445f88bb144e2ada213c9b710d621bc513438f81ca135455e91c50dc629d4080838f15720b8482e865d0cda298c18085bc871f47fc35b4275813209ac21392670cfe09d455a838f14f2230c55f8a178d263ea4467c7f3210e457a461cab501ca1354353908b152e0e7e0318805085242b21c7cab509c61a741cf838f157d0e7e08080e509aa0e7c51282dd00ea16748ff86c6873f11143a4874b21ee43fc2c087f7070a46ec279837508320e7c54b8601893a166c1da427581ca230c36980e509c6499c26a8445119e1a9c84592c1117e22ec548874d20ea28743aa875914c2197464a879b0f7a43dc36386c9249a0f042b6859d0b0a163c2378473135e01d419a806705920ec413a8419083e14ac3008a9c919f430496548cb820219c4956467f81ca19fa2c1c6a30e4a46b43944427a4ce135404c826b01ca285c2c1842720aa2ad446588cf15861abc19b87250e5212d426186e90c0e4284551910709e6106420d8a9711830df4460510789aa1fd481e8581025e46ec04483750bc20fd282ac0e511874b0490d8ab2918317841f6458381ca499c26a86a71182422c4618ab51196233c5618a97066e1c9439486e90c0e412455186c7083619742c148c38d4e039496088bf11762adc19b87250dd24124898904e91831a9c26a88c111862ac455d8abd066e1c94394874d096a130c8278759207a197483287f50d8e46ec279855906ea1064936853f07d9285e9338099142d411e08082e1224930de2af81a2942f285c95f4427884e2ae250bc0e50cfe4b3407284d51f521fd42c084530cba4b0453c90cd247e01d233fcab1157646047d444279562415c55d438f82020b8407291351f7a2ad204cc26b013205641c789ad084e19fc53891c5155e285c55586930666475250bd1c5155e03f484291a901c649348b6876508b643dc08e88b180c621b67e38a8e90d305644d688b3116e19e49478aaa8cff136c0ac89ad01fa19fc555869710d24774557486985c21b8c191832d1ed21d941ac87e3225a1c2a33fc159135a03f445988b70cf219fc557442782b226b407e8aad084e2abc3698869142e2aaa434caad21e629c4842865d249a16d67fc906f0ec5109e0ac89ad084e2aac2da8a71066e17ac1ae881d84960c9c79946bd801201b22f5c3271ef516d617083231ed20d647b14427955a135c45988b7093642ac3518a710dae0cb43b1906f208e1b221c7c26b013230dc21381590b6a4154349848909b6135407288c9071e114c2c088330d7a15cc7e389a8871f21b443480e50d26122432e866d13460c04384870b0b9a130c1c780fb01fe17ac40e88b106b6092c2fa8f190d7618b2458c35f046e441c31686330bd217cc20c842b1356495c4d4481d89c6206c40e903d1161441e35d90d186523da21c7c66b0d261984244838ea0ab1354072848b0bae26cc24d9085190619744d18453116b1f7c3af911e8baf122c07280fd0bde19748428fc7249a2a5482a8764884f16d48e28159136e039424585ef116a2b043368a69060219740ac91c5136e03f430c8fc7084e2a64238847309f610ac03185731f3204742eb8749192a4a322ebc5d7059942ae35783370e4a1ba424d90aa986f09ac04c85b502b203942458c3709c643444da86f11366126c35392c50d9a1eec2b684d91f8e13f44d484190862018c8d789aaa1a303f48e580e50b6a17bc32e90851fa22afa842c49b208117be07e848b01ca13542f74c37891609ac61b89b510d621bc4db90752282268c4d9849b2515415687b9116986f09ac07e848b01ca135461b88a915861abc19b87290bd23f1c54b842b00c615cc08e87490e961d3c64a903d10421ea40978fc1816e18c2653c79b0ea930de07e848b01ca0ad426a8c37157e41d43a68a1d0eb219bc87b9065023a047c8dd805f05e930de07e848b01ca135424d86a70d9219742f7d1cd08a61f543ef8c950ebe42143d445b58b6a17ba468c301134516d60ac87e70e62269407285b48e63122c07280fd11a21cc4536806317a3047487b87652499234607284d506623ed23f3c1590fce21ac43789a5136e19e45e889b28cf3136c33c47e781fa234435a8c370dc629ec8f187e6986f03f424580e509b613545e8873114da018c8e6865d0cda1c2c1808a5a8e6312643984bd181ca13548659244954b0c0438548d181fa122c07288b514ee3f1c54a806324f6047245ac0fd0916039426a849b084e40c435b830b0cba42e482a84528cf3126c33c45ef81ca05642f788af915e22d2466ca79248a3f047d348b5936a4aec4d248af81fa22a453c91e3248922a607e91fb21aa473c05a91f08bdf05642f788a9157e26cc8798a769153122c222849b115226d44d286d309b23f1c27e89a9086226ac2f983870f8922a624d848b01ca03f439890f31f4e211e3b28fc721ee4a12398c4d91f8e13f4536843100c6492453745ef81ca13540ac87310bde20be4d9878da56629da398ca7b257a1cc44db45ef8936122c07284d502b217bc229865d234517be3ea87df192a1d7c3a689b5065a) (ReplayFast.packedGroup 6 0xc846ee4785a2f203ac1378784a2db07fc1028dd2a2b31fd4881473182021cc28a1c23d1e4d20ce8bc858110661f7c39e80eb0cda437624b90dca27f038c6fb483589a220d2898c24b1e6544b62618726980304348f4478984de0c8c3c48c00a24b1a2470451118bee2e82862d0c50a02441e238847321cd431625b84b50672491c857c3390e4942ae0718da494ff136453f506981ca369282ec5731cd541562e686f6a08f1b5c37b5009892e018c83f4c01820e3002420c0e710813f16957813e98030c8c6004d878642078c77f4ccd83d2285a630c48b20e92f462398500954b19a43338aee94370c8c4e44a17942e289c50d8ece944f07cc0ff8d16943707e46924a179d0a20c64188e7891a707cc1008ef491a307ec790483183ea341a360c0430cff153c0c64457801248621d2c3291cbd05ee33f811e824311140bd87d50fbe160487f873d106604841d286c0874703f4862813a82f7111422b817b074604843a4873d21fe20f494e43a387460eac87f88310d81233603192488abb15742ad84809197122c24b8491176122c67c78f5105163a9a35bc6b709e522a62a5818c868b13b4275834490d3040408f4847801207b2420c4d3119520be21c85028fcf1264280470f9596199c56645f189ae04ca1becccd18c203046b14275885a471a04cc26b013209d4554837d02b226b407e85f1212a2a3c24a80630fce29c48e28aaf0e1e297c0718bd08e1f09ac55484db06021c3c21347e7a12a2a3c031849509b605644d680fd116622dc4348aaf1f4e1d9487b85d720fe297c5558681093647022f8c1590be229c455689ad01fa42b455587e714362aba3f3cd87135917c62f8848320f517c60ac89ad215a2aac196876521ee22c483f445185a645c21becaa924ce2a9c96489ad06fa11442f88a5f01e2038c3f38aab05d637ba3f3c5f114be1344353908b151e20141cfc39f0fe917c68e28aaf066a0c04955929f155601d417990d088a329c4080845115560b842f88a5f0e63038c7de45f189a222cc45b85f1106a2aba2f8c3010dc60ce439287270d52176485086850e1111465388101116622dc5138aaf0996297c22885d689971a0450b437d954e13449338aa9116622dc55684cb056a0cd43988aab09ea1fcc3fa87f70f22421c81e906f0fc643dc2f88a5f0dae412c3a681330dee199432f80df011217341be8aaf0d261e3438982730b5e1e0440c85d486fb043c357901f0e520b3425a84c3098e1ba430190a107ea0fcc0ab8ff703060df41c085430c7e014482a4731821e0cd42688aa90d4e422c1648a8f04da20143f987f50f2240f43988aaf0f1b1b4c19482f88e6322cc45b8583223e297a265caa709a2499c538810109962aac17084f50fea1fdc81e90f720fe466403a825f227e3c62265ca71155a2a9c933900914e22ab455384d124ce22cc45b86a306721ca436b86070642132c27987f30f2244842c18a5e8baf038c9534427a12a136c21f85e3246a420a17ac5e31f8909d6135827502b2135404c80e509161f9c17a84db212a109c8e290ad0bae26dc4d9886b10de26a434980630bc61cc422987d50fbe421c39e811b05d60bcc4d1807506021c3c12f929f0e1a0bbc18586d10b0e1c6c2f486468e63197433688d10e11175e84a87311192175a398c0fd238a122c0728a9900c642ba352d26f0e91109e84a84db01ca056426a8427215a1cc44d289b31352018c21f85e3246d1906865811c884f136c072815909aa109c32089b7134a26cc371810105c2417432e91228c83039426a85ef0cba1e34336884114f6296c3718aa4884f136c0ac849b23fa109c2f7865d0d4a1b1c8d1858f0c82234c46a925485eb09ac26a882f115242b417a89b5136619be86a86d30cce41a217ac48b143a03f424580e505ea199c199884702750bd607e82b50916039426a8abf0cde41d492687630eca40f42c090f7025e46ec512811d011e0bd2454d0ad01ca13544549047136522a62f788a90cce2332454ca7721e62afa417c0e509aa20bc4549107210a19742f789b710d621bc85548a99152039490d89b4915320bc4548ac31b0f1abc19b87290c0e02bc04d8d86a20f26cc457c3271f6920be45790ad105d22be07288aea08f26d482389a4905f039426a882ea15b126c83d47e7891603940ac89b101fa1f9c926876521ee04740318fc715251f9e0ac89b1215a2aec55e91c50fcd42b62f7865d11522ae424d9085234629d48798abc91771a9c84546b790a21fca1c7c75d0f2d09d613a926704d60e3c8ff86b6916b0bcc030811a8d6f430435b8ab301ca3f941808a6101e219b41758dec8d6f039493384d50d6e19743408453116a298235bc8bb117e1ada07bc4dd0bc60fb2078c0f7001603c282ac06d03bd1e163ef8785052d2a7e5128a9d89ee1d2a50bc3011fc9230e340923e8d6f1b1c2c2858f0d6d11463a4879108a11e3e0728fbc8d6f0bbc891439fa07a447a1c7c38f04ea499c04c826b15620e7c50b8ab8873f2ac435b8a7501ca135435388c3066a043c3c782cd09e60e7c20c842315262a7c24e83cb07223f2c20786cd014e15642d0819e91872ac435b8a7501ca13544d891ff01fa1a9c364849d152649343b18765192a4aa235bc0e502021adc55c82e11f791ade08080e509aa0e7c54986b70cba1a0482e82d314c51ade36385a100ea)))) (q (q (q (ReplayFast.packedGroup 6 0x2562171c36f06e60b8a986c6ed09914c2e6d58ded050636ca984c60f082d4c1e0e78188a60b131c386530386561c5423390b8a603097c2ce81dca5ff003c00e8092a5fb4bec77382011d994bee0f981fb1e2d4be6195922681ef0dbc1b980f6a5ef0dbc1b984dd0bc60fd269dcd231a7607dc68a52f586e60dc494a460186de0dc430052f383a24b721cfc39f21d14bc608782cca5df08fc76951e985e247a2976c4371fe529ae2c58a6a943b122c50e52eb8ab21704295528789361a8c94346f984ae4baa379c6f3094a1be2975c5d30c5d4ba62529104816713a42768007001202ca935c55f0386151493552df83d207ac00492dea5cf026c04f89f6a5cb013403552e386a640cc38c4c4b868e13ac276834318954b860b981ed0a42008a96fc50f03112ff65fe8bf697ff01fc0f44bfd97fe07cc5fe52dd8a8a4b6e01f8188a5b3157c0ce41b5836a07fc03a41d38a8a074c96bc03903114b563de91aea5a701440cd52d1809a067a967c04d259b157c0cf52cb86522682625c30f18954b26188919e93cb0c9c19489e4a58b07240268565033d4afe2aa857ca52f121494b52b38aca3fda752c28f1d494a76014817ca50b015c0288410805b14e401692318eda1752872c5b90aca18dc872402d805a05f2866c5fd0e2d3a0614782851d013ebe6d28e1b051e3952302c605072e103a7a7c4dd24613c7e29f85470d893c3e24684549d1f116423284f3213a42e273ac4d1212613d2450cd251d0a081479042bba2661aa415d88a11d1e008473a91c504fe3d42698c0e5219922860b982bb02ea05bc73a8ef31a623d3c8e2832111413bce006801b01253b6e2a4854d0e1128ae518857314553a867798ea103e63c7a747c6e305763c3c26e85e50e1934c67478edb03f234c26b8cd711d4d3de615980d904fd1cae7bc872b1a2e07ec683472b83fa1caa7bccd471d4607e477a4f0fa2660aec371872721be16e44c74eb3801200640774eb1800e004c0774e758dc61c9c73a82bb251e0b7a69fcf791dda07f469f4e918a96062273ac2bb1ef50b7e17b8ef8848b0b7c1224e21886213f26b8cd4d03f23be2681c54f030d1cae1028e788caf00fc0c242bba0620c0495992851e1e0aec11e8e20857735c494292b3060240c415d82d314c90aee7878d71250a4acc395835d238a0c0432b91330d5a1aa423b86e30e4e40c42758e9105764afc9478e751a0613747d18faf001a024a73ac6ad0d5211fc7588171221e055c0948faf1a2607fc1018e751d663b7a7d7c093001e00fc7d78dd89d2311dc37184eb1d224a747f68edc9d2307cc0fb8e911d663d4a95fc2d3257d4a766998edd04064a743828f52a57f0c8c4e24d0383ee07d46818eb31a694a1695982e11ae33c3c95991c50602195c37187271ed2083c6b84eb38b72152c942818c9ae34a3c76c82bd1d66443c10d8d709a733d9c8e78d389e1f1cac1ae91c50602195c37187271e1e4a3c95f4f0fa38a0c04395835d2566195c79982b71e1d4af67d1922ea5670c048e286570e560d7495992bd25873c3c78c8287050a0a0c7a28dd70d823a2a95fcf091e260bdc76652bd8e5608f495dc34701314ade0b781731cfd4ace8e2830114b61cac1ae86e30e4e4a3c0f18ac501e208f40728dbaa55f3a2c68682031d594ab6745820f1cfd1cae39586e30e4e4a3c954c1e31c714a9e77582831cfd4a7604392938b8a3e4e7db84c89aa73bfc79981f303ee07d47558f93239e354a947c5c503d51cae39591c5226611c452e8301205229cc92a8a5a848b123c2ba824509e9495626892b7223d40a61708e548e574a4c1809031238a1cac53b8e2184de2992395d03106024714899847f252638843954e9582661d040664e219c4240a413792549c432b2c81481e903c638ac1418287050a382c71b86c11b251cae8e2903106024a4c899847114ba3a4c37189d3251e393c3958acb050a13447da472b9c9e3a5415c82851c421cac0089254a51f0c9c4e94f4b839e061274ac4d12565274e4e2826f13a53a4e57d826f16693a367878e9704023d626eccdd91d1a3c340f98e929d1b07dc0fd8e809bb33b7c76582011ce936ae6ec8e8d1d2a0a4c6d54e8d85220a3c6f04dd99e96376414a8e8c9a074a3c68181f31a414a4e8e283010cae392a947c1f903ea3a0244fc091113d4a362a58186a50b003400790dea21f15948875281891e13d23c3c78709e949ee0f18ef8a4ab29940f4832124a949ce1ff926f894613ca933c23d1c4d49560f18e2ea4931c9c39486ad21c5029e05380a50045491e88187f5207a13440995237892210a4031845521f241fa323c64d080e191a91ac51b0a421842395c1a30d5a159439552198f0e440a2c3c4330b0d1e1e3c387f2a41f10f42f1864c85830c2c8cf416982d205b416044e58ece1f3c3b284e5013a0e1c3e391ff894e0ff28f8c1350ec547a624b811ea03b125c80e51e389560fea8eed0c90e99195e13c86590cae1c921e9c3d30045389610b8e249ff707b40438ffa9fb304240aa8153021a3f628ead0df0e51473e01f88a88b2701ec05645878c0e0f2c325840f0b0e164c23e9282a26b039489a51c9892213d23c7c1010f1d47061f684c3224546b694991c8a06f3eac81b9102a353080473d483781ca20da8ccc51f0d150426093810902a1461600c81ec9f5f16e47d7518184de) (ReplayFast.packedGroup 6 0x4fae0728fb4a7770c7c9dd4595a146448a2c4c5950b12438a9ddcc9502794ed63e58c95277511663b393b50f9e116420053e9802a006c054538b899e4f2a542c2e522f5048624a8120876312541d849a7884a2a12243c487134d4b0e14092c289cb107c272445182021142936c6af24d9473624591cca4df4e2c1f74fad9f5a1ca2747c32b013a108c97c8e8f24dd4f9e231871a8b970f342e550a7899e429c9b953458b420eea91cc6530d19489e04e8423244e11542518459027a48e49a2537981064de2787c4291e1d489e21191c7244e1fca9f2c2e505a62c5a9f1c5e10c994f860318cc484b309643cf53df859a159430853dd8b3a1b32428c8510f394f6e03681dc9a0f080c6834a4b80c6292a87cd0f9023935de36986f699ab33540608d76949f018c52742d785ae0d4a339d37d0ce54f6602d908ca7af0e5c20853d58b86183a9e9c5fd084649ca091c0610245410e821813aa4a7494c42d412385ba048a2a6c54d07d94f4600b801d06e202a42085227992a489a9e7c243019d4a8e07e90a8a5431124951423b84760d42154d2a105511a2e28985250d1540be267902ea79b178c21e83eca64f05d4993537587964dd420b53cb8dae4f262e986f6a78f174c7c553c584ba094c53a53c3885a108c59253c18b3e0ed28adc4e922b54efe2be8377277b1eb440553bb813a04e42328400a7730f2c2179256a4df1d9c64a87cf0fe649bc1fe53b78d5e0cdc39453b58ece32543e787f324e54a561e5843325294ece1e5837aa7630e5c24053af8dc6420a71ec6e3224638f439153ad81ca114a8dcc0fd237147ae07291eaa3730bac8dc53a589aa4e929d5c0e515a94ea6006801f01d94e9e9638b48a74b03944575315a62a1c929d1c00b0a2209f2254c387095211a28c1d183069d4e8602180f4a73f40ec2d1c5a31f661c1a9cec2051c7d2a862b98aa0a4b7496c3d2539b808606129ccc17502e20b3a8c1c79f207a460a9cbd02508e244ca891c6e322454e562f491e116a54e4e19383a2a72300f4077538f847e3d029c6c74d219246729c5c5490bcd4e268a08b5ca2af455c37b5387864644129c2c5170bcd3ede2df8fb6a707173469d81fd04063b32882c4cf220941e683c82faa703012c011537f86a246c40995151a2a20fba9bec50b104d41b69928aa681ab091c06740d381a6035483644ff89b210fc27f473b8bee1cea9bdc09102654de602880a8a1770924854d0bb217112ce8068607087212cc25a840f08fa1c8a836d0a920d94dde2479372a6eb11d426451738dae45cc37a5373899e13d239dc6310e7610029b8c31b02794dbe8ab8132a6db2084425536b868e0c1472d4aa5a6ce2a9457e43938d620e4a9b4c6e3067a1c929b3c281154a19b45d953658d0a19f42955357893210d427e435584ba0d52995d35726562c0a9b1c499072210d41db53618e7e033a9afc7a106a540363038439105e403427e535da1421c8a9adc6af0e451afe34b82db0d7d168e29f85a2a6270acc2a39312a6b31a5c24b879d0f4244dc3f190f7057e3eac146811ea6af4cac3368bb8a61b1494290837326194c26289851b0b4544f628d83710a420dcc9844489891244f299fc1cf267d1aae16682c50d5609f29aac6370e454d4e0398c8ca3270bac1708acc82db464c067416b82d605b417f5351808622a27bccf7905554d3e03d80a8a69b036413e41f18ae607c29a5c08709913e662b98f9883e3092c0f845758c3215d4515534985c22b3a9a3c47108e60b221cac39500d20eea9a2c09d07f94ca6025806a9ccf4ca40e98e66a3a70cdc8e95343a65239429a0c50f0a3e1a1a99fc54f25b54ca66cf81171911042e16282cd021609f20ecc1d92652077a99ec6af0e5111b623684c8877b0e541de533b992a42e27d3c7651f4d4ce617086970fc61e2c7d582bf0cba09b415653378dc61c3299ac1e31dad29f653e81dea66749345cc533180c62c8235bc3290d6d0fde23883f694fb29f4036532f86564832996c79103c60bf2995c6670cd22bc2994c04d034546662879198a64f05bc154532583c60bea991c18305654c8617082eb15910d36124830f0bee0d3431888210f454c7e12486930bea0c749715173a2e60d428a6c007001202a2838c499086a41c23dbc31f229900ee2c68499086a0e441da83bd00761eda98ec31f02752276189889d26051b0e24b82f10d854c6e98d86690cce2b5298dcadd0cda2d8a98cc1ed0a1e063278dc371089212020dace9f1e323dbc0da8d3c99b733a466d820119bd0b2e0ba81710595373e78d8f25089e373a794c44f1e513dae7ba8def089e3daa4ebc31113ad21d615982a90ca609fa439c87310ea008a5e8c15302aa12dc5e84ea5893210d427f49d7861a0c4c4eb402d840a00b2122c6970489175e08085d6865f1a741974a2785263a92468c1f311a120c65138830a37f125c8df507f892e41fa39bc36d0e6d0f261b683c8a6230c049884e2189b238827a5c0391e95476e04181e8a18b126c8d14813821e476a3a8c48b0ea10dee2758812805f00bc1bd46f189c61bc2360c15921890a9e15386c0a62f136c8fe53038dba0c4c90546798cf2414a20ac2f90f2e44e4821885526050f4e20a841307320f4a319c8210c654c5635686a921c64284393531385660aa43298686a40b018c90253118d021c22987c4910916)) (q (ReplayFast.packedGroup 6 0xfc207dc46710aa515a06ac05d08322cac07284d50262288c81e82f10fea2cec98b91031665017606a8b2b28d22ccc02e80fb162602540a843c59d6248720a8c4d51d2903ee04a865d02b21b0459f80fb167a136ca31905308e62cec3368ac90dba0c0438584c702a20c2c1e2946101950f1639f8791264a29d207dc66722322cea02ed46916662cac32e806300c22c7c51f849900ba2c4ca318b3d0cce431a02ed46916662cac06a809521a6018c58f805d00be016c24580e509aa197448088ff0eaa1d643e590f720ca47a48dd846501f60dd429d9363164a0ff41e287b4a3d3018451f8063163e03948f490c7a18e2ceaa31c15914b90356a3184d928c62caca358b130cba51bc59d849b091613f420c80d505da1b1c51f856d0b422c7c0318431164a46bc27bc4f70f75035624d84fd083203947e38b1f00c6046c3a7874508622c9404f80d4994f138c26a844521a61b74653546fa8c62caca358b1305e2288ca36c0631f8e2c7aa35c65d02b251ac7f08b3b0cce19b459e8ac914ba0c04239870b098e053aa35c1590cba12dc26d814f167a199c81c8b3aa8c72ccca319469a0e62caaa33c755207a421c3fa871508b613d2a31d46308522c7aa32c31f02661d5464a9087217342e423391e4a8c73f2c9e15461812229d2a2fc6dd22be5176194885522724c9274aca75278a024474a545b83c638b2a2cc09101a11ede07e82f10f6d515e18e91e4a6bf43dc9af5455893a4622a29c4d506224faa904c329241151462038612a5970c9c965516182ea05c416243778a620dda7c9cf8d1df2088c76249f38da6451c905423b861e08ea3b4c76909e9114e34989ad09aa039424484531345122633682eb0911114e4d680e509aa125c3498711060245844d784db0a060d9420c823722be215442c85811042114c32e870914fe10c42e689b113e618ba2dfc0870b7e3e4a849d09322054376071866921b9513e00a801b01594cae9c2932aa89b112c13e473b813e1ceaa25d38513894cae99589c6a70b4e14509867113fd4e16334866d1401320667980b519014cae33389c09d473a8c7064e7383fa39ca809c50d27093a8e71381f919e52f3e98d8b7516c219c456d49f9a6562f3c5808671176d27ce4f989f90bee28424f9c5fd0bea27ca742c38709c2125422280e509aa473408e865d0e921d3c87f85ab0d2246bc2b686c49cf34fe4947872291a7169c2d286a72025234673c88d311a23b3a73cce851d4607dc73c54499ec63a9c0d48ec49ec313747d14e999f1e1aec7c44de59bca3a647b0535d83a22a327e2c387083e02747e251a189aa4682851c4db214517662ec935ca88f1a9c1645129892244a29e4c4d7279151160788df6a8870b8488054418936136c18093110d0249e42ad543f864e135c36b813b0ec640f489c906f0be20bec0fe86f6a87b1e44a1852b981c64ae2a1dc15920a550e626b93f6a86f1b74a1ac327264a410c3cb5433866e3deaa18c6d7264950be36b82f8a83f3da41ab8f1885a30b441a75415863a1b4c2678491283e13d489487f30fea1ffc34d8699210e41bc3d387170dee1bd41a785f90a6a0b949bed37d0ce93f4680f84c702ca204a3c0c30f28011b3e1a3841582b6414a069c6d7062241647e884d7082a4a44069828d282a193c42187811aee1b3c29a8674a147428c98b42db85b6449a98fc2f1263d50b63ec942b90ba1e9ca10535580ae067a851c6e30d464d548518706a853126c79d542784520beaa12cff928471974862525b899e124492d940ea84309244564825891e2094981455b8e161b1c364855b05dd047e08082e1023d0c6616c8318a83f1a4c17890768a9b3e2c75381fb1df1109e21f85e309b61c34384842709861532a0ed06f1aed506e2f0852aa4f31a0c720c53f0d8d0da61b492789c4b1a8c3944a4b80c2292a70fc5430705359e144828d1c31358e72b82f71c591db63a9941482ff1db40bf4d5f9abe39047128d669abf357c10e822f1c3d357e6b182191abd5066049941780fa053a037c011001201baa0ac64f04e5504e72d8e5f06ae3912a08c4c702ad503e16c912690d30b64434512f892a44ba9a9c06326a5503619c82baa817502c14782891e99502e6f782831bc550266d28e4b8512392aa03cea71bee0a247a8522b997a0eac7c051f5802600640564f9fa21e159405792350c26184480f850f21c5188631086271f3d035e06b812a9c9f17cc9154e478d261a5c5674ae39c9e38ac17b8e469457113407a45798e0a47d22bac575145615e45715405a2f203ac3ef875f0259500e025806d1a0f002405648a19142341a1d7c45d08ca0eba08ac49508ca04541d754018fe64ffe3c8910b05f12146369831f21520d442338850a4571f2c843922aa7fb0cd41b04399881e104c1cc80a8a7f70a648b5827d00324c62038c04d038a01c26d6cdad051a3a72450d3fb114207fc6a353fb840a08046924d079d46341c450439ba0460e6a85fc6e3217d4fe62e381eaa7ef038c7da4fcf9f9e471a7f9c42f1fe54fd67048f75051e3aba9f9c0d701d94fc6225868ca40b10ac902445f861e39d21fcc45f07f21f22915c40107fe118c91552e38bfa0c7412392e2a2d7002c00481ed0a3e09f2012c0250a5a0dde1d5837684eb09748b58274a7df03941d1509d865a42749bb42a985520ab29f6c1110591) (ReplayFast.packedGroup 6 0x99c722514785e23952549d1470e2d1bc6178913489ff447427f45ef81e2369227fc4ff20a62a5454780e51b4a03c41808e5505c229b48e293fd153223244d444ff952e13fc4d48a8f0bde19743338a950936468c8429289153113fe54b86c115322a3c07292d309fe2a4c3789307a2322a52969c49b24362a52944d0f314d949ce843871aa4af1c6c843873ea4234aec0ad5117892a445a907c33b267947be04e80fd242244ba84bcfc7152904fe07e809b212e04fa2d1c6e32076136c52e87e708e243ec31d85a2a2371254031911aa3db26c44d98573135111a6222846882db107c08082d902d946f60a580ae87371eac1cd42f589ba0bd28d3c2a51a054326864811c952344bc548473185a61cc28b8c5190d62431e13e82c8a17b00dc8d3509799464812822c32b27ed1e1633682d50f093f6616c8101153d3c568648a248b2316449f14e85802e00840898f1a9c930cdc1664e3780c60e1c04f841f019e3c542004e338d4612742c486cc88bb1ea43f9845d09e538c63518e2525121c92715c327287138a602981569c3b158c8224e0b89164fba6b0c59b241d33d62488cf18202048a644c15502a611fc26390ae98ff0674969819b0a36001c7ec4aa3803a008409592a0901f4ecc5514809a51a340c384475381c61d4a121c49100c2090c211809f019e1cfc3a287cb0ff249ca3d6c4d527d51d4e0728a5e8e5f018c74245df81fa45c22ecc7070bbe17622bfcac3067626d2283c45b227505b6031912f048e027c0b64399a12e44ba1bcc53f0c6a179a022c5b90c72480a019c399015d00be26486e30d65000e0f18e2b000638c429b802f073a33d470580331c5a01140c280430072364c08b8c7e806738b40d280031c6214dc017839d19ea382c2e68045006632249ae8f4b038638dc7198c7f1c3a1aec2ab857e806733d470580031c6214dc017839d008a06942e68b3f1c4e2cf401f8e951c6e49fc2a28e330c4e1aec283880b0f5a00cc0788d92806700cc1bc40458e5e0a8c0198d92800700bc1ce8cf51c1615440228fef031a06941408e2b101e31fc0e99159038a38cc7138e1d0a5a189c2ab857d1c5a202474a82990ee61d4c71b8e290c9e000a407ce2b1c9233d4705855119e100be67a8e0b005e31fc715880f1c6215447248cf187ce38b2407c80f19ea382c67881d11c66070c70e8557005e14b40d285cd1c5a31fc1d5802b1c561cbc6448e370d7615fe2bf880b0f5a0dda397c2a3054a364c71b872f06f133c667a8e0b19e2010c0c282a31c591cbe1528e37089e0a64714872f1c55203e0178c7f19ea382c2e68b3f167a00fc716880f030a0a8c863480f99ea382c2e68b3f167a00fc7138e2d1d2a38dc0178c7f034a33c41f385450aa238cc71883ab0c4e0ddc3d9880f217a141a1bbc02b06ed33c6017877ba18e31fa017ccf51c16173401c81d31c6614b40178b3f1c4e2cf4716877b038a387410b92591ac11dee01c8e951c6e3fbc0c28e3105320a8c7148d931c56113c397877a805f33d470581d31c6614b401c85cd1e9645640e7854f0aa238dc71891bd1cb233c414c82a3005d47a603691d18022024a8dec06f0125433e0e590ce99eb07ec71c4c89854e153c33f927f007233d4644934303fa431a67accd918b6045c67a4e599cb233da731c44f1cc500be6c98e291c56113c397802e991332240fe8c7ea2b300e49834e139c5a07e4709512d9b36045c72650c79c56392608b8d929ac7358c72450bd8d7638aa72cce5903fa38b2833ce711cd61aec72a4fad9f5a33c40f98cee9f5b07fc0fa8e0a9d2b0a9433f4b3f967e080c0fe8e26967f38d40fa8e3e967b33cc67d81f719e12cee18a8b3385b2424a595d1b128410d4e03182f1085615cc1a987a10f7a43dc592c3af225d2c7e080935896270c3c85e450589a202442824ac9893a1a9c93a4a3fa01e1b1a315c0510159017e02f862a913b0bc444e40cb80c6107c0654891870e107c200419183222242511c6e52459274611e9458919f233c94049018d02431247fc32926491ed6178845e8ed313549d6474b8fbe1d7c869405d80ba287459542eda25a3eb207dc1651cb5017602e89d101fa03ec176874b1666134487487f30fea325481e87a9016a04ca3a5d46d05db03ec02e89d105da2caa282d1bd21d10bb607e84d501ca122c08e87490e9643dc64a903d0b021fdc09c80d5237643a4592808906ea2ccc1e5815189b204d621883ee81f701744e880fd01f62cac072848b023a1d243a58c95207a1ea405c80d481f703f406180bd0f521d8c81e8b2b01ab1354072812e80bb1974595805d0832035402d806300c2030c58f8a3f01f62cf43338b3b093a419a07dcb1f083203ec8e88b3281f703948ac84d50269035602e84191656122c07284d501aa2c4c07d8b3d02a22ccc26d81590a050546a068b3f083210a49e18b1f0796495c2f481310dba0ca43aa8759210e43dc8f6871a81f7106424580e50cba199c59d8151166610a407d8b1f167e12748d141518936056428240fb8da6106421493c326e62c7c1e587f30fee495c84390f70bd247ba06ac05d08322cac24580e509aa197406a8b3d0cce2cec07d8b3308524dcc58f87690fea0bb40a88a3f167e1a8c80340fb891603948628b3f02a21d2c07d811c82a3122c07284d5207a1604837812d237635dc04483750b9a))) (q (q (ReplayFast.packedGroup 6 0x253c07780e5020228743a6865d0eb21b1c15790f70312445c2d08930956b0084292827f001e0c0434080ef05592ab64a484d5001e005c353833514ee126c24e80e5129624c403680630852201466287f5088640f4955874d129d29ee3538a7789da043c78d4a75a38a0cb44784a6f81ca2522533c951066223c250fc4bf097212024ebc9d703fe07e476849d79a4e07cc68c49b5896e4c122efc49705d6177a4d3c0fd22351b1624d86c493470a6498c48c5885a1412459c9a7235d21b605b8c5a90d7001c683482f9a4634140f98d148db71b74905908925011b663fa903d0be1168e9b9845b23c912a60eb8c3703bd0f1626e915a86830924549424184820d042bf84a9078a168c36c82d904d51b6627f86c105c22b0455587e10202039442b90f7222d168e25483c50b461b048148ac115561f840808a1e8bb30c041b245a3895209ac53f826721d912a61e2815904d60b6489387a121ee12a4080912f212d12a689387a121ee1e7c81e90d3201221b21e2cfc720a6056413582d9078a3c64829931702b209ac16c81010b4622dc4598a8f04ba12548978aa90e921cf48518439210e2abc54d84e30d3a12a484045a38202414c0ac826b08a70b6454f43c5a0a6056424d85d8848309042bf845304d6168c53b931709363f1c2ec8a6d00c629c407283c5087e4f121e2cdd7078a32ba2ecd07b04cd168e2d18fc714d9168e13582f10b4617648b38a7a8bb3136c8068a6f083e10fc7b645a394ea4f142d183530d221a4c185913314f5168e178883888a709042bf84db25761f9c27f905314ee114c52d830126a6018c646836503aa097c735857300b9114e53b82eb1ca9105616c917a872745f48974341a4220d021c4c4db072646da1a0c57f04820d0452e847109b6140c27f839d20a629fc20a85a308a60e2402e8a770ae6018c4da93531cd6323418081d506c90e2608383310d3a3eec36d86d9094a13fc2bf8c09180e29742418fa70f8e0e241b592290faa1d24829806320fe481c462853b1555105645590fb1cd645248f6809b1ad10d0613584150681168e5608a7b203a2af21a0c34113ae397a20ad025072711c49b442418afe0e4c20a86e326b609042d186030bfe136c80f84e71546268c435882f0f6e4d942ec49a38afe0e4c20a91c5134609022d1d1c50dc6407c2d189a3a2d209aa455c6e3273d168e4d8815b0d6a136c27f85030ae6168c735482f8afe0e4c20a86e3203e09044d688331345105620a826b04820bc441790951532018c455482f882a09ac123824105e22a5220ac24109b6299c4db882f01fa026c3d487670e8a3f1c21f8a99240a2af2120caad04822b0424d86a70d92197450e8aae848347148a9826b061610544d98241254510568e28414955b4634560905309361a9c641815914d209ac03282e52676091c54ac2671e31299e24b8159113a29a41638aae94c7126c6414a23870e10742f991e3244120e603185730856440441c883b0b56406c59248ad81c61354244482fa422140a3dbc67d144519ce2fa88ac872715fc1c98a948a771da48fb853b0ce50906120824900ea1edc4d987ad15551ede24d8a67190626c453180fd05ca45da1c9c393228e0e4c26d84ff20a61edc1238aad0832140a3dbc39321da0bc4349834709b608dc13387b7105e4b8c4d54a958afe0e4c135809909fe414c54a4aad9366026c948806326c12a5622980fd11922aac07292910e92445a53cc0e5222d26d63a985ee88a7114c4d94393872609ac0ac8335113a1d4c07883291bf5227618093fc87270e4c1a3889d04ce091c4da849b1906435a44ec247113a0d1c0328b130f3a1e7c843903d22be434c348933b1555299e24d86a727b926d68b38ab887270e4c4da942d04d526d60ac833517a122b618e878f8dba2a4a1c9c5f50c32043c38884db09ce22b420c93170f1e09ac18e8249263e10ac27f8a950296050c24c826718463cbc1c993d4915b17d430c87110f1e09ac18e82492512052c1338f9528a23caa3c7c4db02b2140ca288e6e8aff1e3c53c8abb156a4c1c55f857f15861a4c456826b22de26d40ac8335213214049d688ad04d61e3c53c92d314ce15fc5618abb156a4c1c55f869322de26d419a8159021e11c41648aad053603941948d9ca75b22b4135878f14f215fc5618abb156a4c1c55f869322de26d49acc15927f94b4e55d8ab5260e2afc24b82c7155915fe3c78a790e224b4c1a393590afe0c1c1878f7aa6b32aec55a9307157e45a4969cabb156a1e3c53c826b0d820cdc4da83272563026472f50e78012063255dd10325a61fd254bc10f0d5e439a407c3370d5e38cc392478f901e1e3c4da92b11569203e3c789b502024c1c55f82e123960cb41918ac30eca203c87b912e8f1f1e3c55f8abb156a124408084d122061fd43fb858121ee33d403a8aad01ca47dc9d69117023a0dd432e93d9152d1e3e5568abb156a0b843c74abba6b209ac9838abf05c22aec9838abf05c2040487b8a2515594d669838abf05c2056472a509f820209bc84f51958b9a465299dc49b27b94c1e99d9119260e056a99dd11902b24842983d22704d622b612388ad0f3e4b4e81e90d31559489e24d815920f92aee3d09126901f03f499d8a970fe64b4c55a8fa5244e203c55d52d3826e484427f5147868e056a27fd11d260e13fc8a3826aa513) (ReplayFast.packedGroup 6 0x12744ac80ef00da24ec072806318ea0264049809118b120d6017812111b6149401082b504fe20d2430c1c70d8d20d60908521003a146c00b809f0bfa185c05681a310c10fe60178121001e007400b80ab110e027497c83f911fa1c544bb88bb00da20d449d4715813a1b74212871483170084292827d024200bc46d800f0a26227c47189590916039c0798793209e23f432e86a70d1640e436390eb0315227e090802f0e5e108c47891c70fea40f4498889f01a924c6211839e91e30e7c46f48db9302108c26890e90fea40f409880e512e9223e22483710a36144c81c88d30d8d1a2e3458dab050e0a2c6d6487d81ca245a234ca7b093a243420d9073122d0fe634e80fd06561b74270924d0ec61dac42e871b07f24c3c234895890c335ec6bf82b91add217e4eb8e871cf607d468447e7a4a61f82397c4d109aa25620bdc4c70e0d00be09080d302f61cbc0179227110900be090817b01a61cbc007802101de139c1b98449003a146c00b84d9215a3f1c7f0806d02b204ac551888910f603943f386e300c600bc44785f318f51cbe24d887914f623b448b848b020203941b7872f125a1d3450e87590cba43dc88b811d0246243402d908d11291cbe8568927084a126c98b843b0e5e24320bdc13701a60484007801d002e05ec04e80ab0fce3f1c036885e8fcf42b426c849b09ce1124010801d02564c343518e85246a4eda0bdc12101ee3f1c07e81390eca43dc3f3817b14f2257a3f3d3170832136c27387e690bf243441ac06318e51f9e07e81390eca43dc04e813715461b44371871512ea29e44a147158ed621743b387cf0be60cac9f384008c9f13641fa414186260502229c45300b917ee351883515810c6649c8fd911dd05ee8568fc71279034e0bd80d30241050636e85f30e2d034e0a081370622430c542876b10ba45eca29919f05b2034c4ba89590dba139c24d887d11b63a12069d17b05b2514c35a80d312e9050632781410bf625d436e831904c625622fdc6b506ce122c86980e50eb240f487b87f510d2440c38a86dd0bf51c564c08909021e29d22fdc4e121a61d5426a84450f360f0c81e879f0eb24194843879109160c4c38b816b0e2a0d3c2fd86990fcd193e0a086b506ce217c44786dd0626221424584d5143a434c65387550eb240f41e18791210e41943cf82f90e2e0d3c32785fb0fcf0b9429d41418282221436b836706322564430941512e90c6624d8a7b12ea0c6447c4141801e008407786d709a6122c29285210dde1bb486980e50eaa1d6481e875f210e43dc3fa884f10d2440c37b85cd0fce05044c083132199050636b887d09da1bbc1b783730892126c53b890909b20fb41898717261a10fc2f4814090fb1a44353890906261c520a0c49b158229dc0a0805d121217cc6d047e7910e312c26c8aa282f705ec3f388f10fea440c443887d110923c681e90d311091f9e1888a850fce23c4a29919f12b123c635184eb09363a14a2988db92de320c46f47e7a1861d8c8379425062244148618763207a434c4ac417b82421f9c46d88f11262434c07284d5207a05ec3fa833b1f5240c44bf493191e2236c09087e7121e1e5c26986a301ca05ec087833b059209b4187942e921f1d7486948f182423f643f348db82421f9c43ed42314391f9e35187e709362b0453b88f905b2449c3cf906f106a50944b74835a062052482947e792b24c3c3f3896f0dc640c480f830b11f20b6473a47e792b24c3c351925b26e623e43f9810f14ee407c19d87cb093a131c99e893902ae17a420d91de82f740fc47e41218242243c46d87e712a205ec4a6849b0d462afc43e8a7711e20b6489388350f3d05ee0bd887d0fce2544090890f14de25244a78931155b125c16d917d10d12526090890f05e244d44a4417b892e048448782f102f6253c537938c94cf432c8ce417b826e1f9c4a888db09ce05ea3f3ca670eaa1f9a53ac6a71581299e46d8121121e421c533887d0dba0c4c98187e10e2a25344788691093629da533cc9502424c74487494b891641aa46dc94b11b6440a498d18d11e1236e3fa8835a07a1f9e869894881ef10fc07b417b89b60ab2090c121129e05ec4a68a6711e21a5c17091651291048641a894b09ce136c09089510cdb1b04156c6e3154504860bd894d106a252c24b8a6711e2040417084db0cda236c18086970042149413f800f09c60c9453783a310fa05643f3894901de24c4090865d055920d653388f102f6253453a883512a129d653388f1281a0aec43e830b235a2522533c17b129a299c4a584d114ea253c8e28951119f1a4c4674a7594ce252c0bd894d20ae2522533c66d11b605ec4a6894914ce253c18091c512a223249ac887c94cf29bc0bd921b129919b633689488d1736ac985828505123a72336c0210a4a0a0413e817b05021a2c4a6866d001e008428980f501d637846f68283031a36ca0bdc17b11e2299c53a887d238a254455688db12922b0e26a90449583139c24d8f1a94eb05ec4788aad0a4a008419a810f04fa511a533c17b11e2252455688db129e144c292868d210a252c242907482f725240bd894b09aa126c15a8aad11b6122c42085d7129e1d24a318c9510fa29d453393f682f72ab446d8949090a039c08082d302f52ab6556887d157f4e944a44aad9292003c29280210a262ab4478827f156a)) (q (ReplayFast.packedGroup 6 0x435445b4113a81a0ab207bc4d10242108c0c540a38282028c07b84530246096c091844102262562220c2f1153e45040808907212a23f212dc7fd0fea1ffc81e87a705b6434c47c4123a28a096c089895928a64504091888682270dbc0078371002e044a12dc36f001e0dc400b84930227126412d84410225124e8b3898088a7050405180f7092612ac22984f112ed114e24c84f108a6514c8b38889130e1abc53b445380ba040422944f185e2434c8d883548957124c051895906de003c1b9801d09b210ec04983ee892705048a280f6828300bc0a0897b07f343044b3414181461264017812101ee259c24583f9212a260c86980e528a61d543ac888b210e43dc434890314ee1abc0a0898a87f300bc05189671312134c36b836f06e6434c3af884f09b210ec82a83ec8633135c3a6875f109e4292051c31901450d363fa906f2796231a18cc02f07f203dc09084ab0632124c278834d0ae625043788938869b0bc41a6896f21a646cc3ac434d85e21bc449c841d06990c6624984f109ce4c2426d86e31546407c17883190ae63dba278c9671656434a249c93d1306257c26a80e5092512ae01783f901ee12ac4c39167130512ae07b802f024212ac4c5942b028112ae07b83f9263e00bc984800f002e250c2b9806d00c6331a249c2f100c6229a246c6ef04810fe60d080a381ee00bc09083f9127624fc3fe87f3192a1234051887a891b24ec49f84d1104a250c3fe87ff0f4e0b6c47786af231a043c19d89410dae1e021fcc12101ee0fe420d848d08aa1ffc3d38b1288d33be479381f71f150ff6333895887f304841c380f7083e027c589879d0f221f2c1fe84ab061e4c9445f40a381464dc2091d18d12fd044e03583b681ef00bc49480f7123e123c09084230246225426884f30ffe1d1c08940f787f200bc49484f1125a136c37180f708d10fe60d083f883171a4c36e848f0d6d048e017818b07f2048c3c684db0dc611a61fc8927005e24a423484eb1546407c47691bf1076406c24944698ae611a23c6c929125a13c68a08916824700bc494891f0242062c493842509a20fe4091891f091e0484493842509a213cc3fb90f70927491448b43f98242249c212802f125224bc36e85f32442216c86c83f92226247a1fcc121005e24a4493892f0be61b7491088570f7a21643e7882107f211a67e3890c87f310942498573070e22ca0c5c02f0242062c494892f0d261b740d0891f0846123c26886b684b70dbc1b8825a8317062c0d0891e84b7126422093c08343003c1b9801d09b23f1c21f809322a1062e268836f0316016c031890d0b3e1f0a0c5c121084600bc49491c70fee43dc83f812391da13bc00e8017015a20fc43c833b021e05940aa40d38676407c0879410805f04840078521003a005c069818b0d460fe40918423005e24b426791c70ffe1d1c0d081ed015a027c41f88790486033c11b825b15920cec0368fe884b7471c3ff87470486033c12589270a36005c0d1825a8487018c121849d1219096e2ce91c70ffe1d1c0078017019e08dc84593da84870dbc1b8805b00c64d1448641a18242108c8e387ff0e8e2254089c061013e4f3a017c02f0316048c0d0811304861a8c007801700da048421185210a36096c0d19301088618443948f8706b2399212dc6a30a4a008419b93b7059248d413e929f053a48fa121c6a3001e005c0368121003a0af4056851b002e067c290801d03da14940108e4904fe027c6328c6b18c631a415c82230486224a089c00f002e0684036818b0242048c21186a30a42007428d851308e6044c366825b0b4e18ec0f680ad033e0af464c880319490af60318061112d096e0c586a3022611cc36685210a36167430841a183161a8c275849d1e360684089c021002e4edc3948339022506860c586a3211648d2091c18b0d4600bc0698121001e14940108017123e048c19c90af098e096c13f8469093a068493a806a8343127447e836f06e2146c00b83bb0b42226c0d080611936330415e8cb288d300bc0c586a301a6247c0908123067242bc263825b11fa003c00e801700da24ec03180ad013e0c84637425b803a005c08780ad02ad048e35184eb001e146c00b8887013a03f43d4876521ee096c2f493b70e5223f4742830b090612740d1812300da24ec09f889b260225da12dc88701fa02743d4876710421f3c23488911276127445d8ac90d9a25dc44d856d084a096a234c88701fa23f4742832308d10fe60c586a309d600bc069812120622a2418585e907f2247c8e284f111fa221c742810108d312747e2893a87f3062c069812108462a241fc8917252e1fd481e80d5246a022497b43f989e21b8c27584dd1545062e090802f11b60fe4211849108aa1fcc84387e125221e340c58469001e0084282886f09da20d4340830109962ad407790390566223c36386a7066a071c1664835801e008400b890714f612744b780ef00da20d43f3c0e518f91e3609083f9084600bc46d84cf0b521e34282886e8f1b0fe42678121005e236c21187e70f1a1414451478d87f20484211802f11b611a419a810f288e09b426791c70fe61e443c6446987f2034c2488121084600bc46d8917099a4a5c74787f310f2421c3f0846911d920d6031894087f300bc09088db0e5e0fe4069802f113e20d453d88fc913f003c010801d002e) (q (ReplayFast.packedGroup 6 0x28645838e3315ce3c3c3fa818b15e928668c98f68907f1344214883e93170c9c09f4349864e0d224c3c6e3068a2b741858339138e0d2637187ad15e90d163718347060a0c3c1a2834902ca395a1a4c6e3130e0d244c59155138d262e4c386e306920d1c182833b159a262c16c8e4c93170d141a381648693261c1a2834924b60b640808a9f15dd0d264c3898b061e0d143718347060a2b1c1a49102868b1b8c1a38305068a0bc47b143459316261c3718347060a1bac368834515962c5418a8f5d0e423d7c5118a18868b262c3718347060a12d47f09147096a3f8424d86a3061e12fc2758f7b144e05240a58344869342441a7834906a1262e18786e3068e0c147bd898b068e0cec0ad4345868a3e346c2822f1d890d16811834494f31a8c24d90c514ef1504366438f8e9a0e3ca174a758a920fba537c6690ce22cb212cc25906a928ae8878ec4930f1b8c1a3830505ca3d8a1a4c6eb0692289c7c68213043a261c77c4a278e423dea50ccf11061e3d74726834b116e1e7450c8d7c9447084c10e8ee5200a35f250cc791284d275e75d822f1e45268e2eb845b213d262e371936a93131e443ce498783da020c6c24985889a51324c1c431079648cc8d24977863e42e24bac26f1e8d05fe29c817f0ba9259e1018c3e92bf2fc4628844f189925462b2819f002218524a7c44b089249f24a6d3bd0af925260728af0928719c43348aaa928329943338a5e927f18e449ec5b90c2124ee01e8a2a919b1c044664939806a1124226807b270124c62269390920f2fbc08b8bd488db11ac236490383ee345c1f38cdc91fb3c8469281fd1d9d23e69c18d3b03ea3b9a478d3831e2d23be47781ff040607d473e48ef91b6342c0f98d1a91b707dc1008cfe91ab17d454948cd8a8e4fc2463c50d0a1e183a204c409081d02a600b801d015122de0a5835b02b522ce9dd87f2881313a423a84090991228e6f28a271b5e0a446fa489f86ce058244dcfbf0679225e06c80ee905f20bc44b8e8303ea39da44bc1ff03f23b32449cfad1d450d3612b834c8c5701ec203862a911f05c47cf488b84b638f208fc497023d222626b8d7690f71254466487386723222437c48b23ed21a63578e788b2b096c2ca4863908e268a362c6a30d890de62dc83788ed3122c3b44071807201c2423c29922d51e361b9878c907744f40174835a5ea00ba171c2e3005d2096123823d04d5200e08093388fcf027c9e947cd85aa2c7a3e1d277276d1eae27493748f1b4f44017478185464e8238aca1911210d161a281a300aa1eaa389c51703451bc601a92588d6f14e40be40db853a036c638466d8402080c677464f9e6a3d12221d07d0885183626e83088a770d5c2514507830e061428788468947476c2514463a3b6118a278cce319d60a1c67044ab8a724a72231c4630947054c249c12903d1118e1ab91db251e357a22ec45d1d9208746b6445d8432085c6c644598406116410c821719ad1166687821d199d114e75e8f3f045e35e2220c10f0d55108672e8e35043e388a1fec9fb1412199c50343f9a2061ffc3d3823b14e1041e1378323020e0b4c9fb83a3094a141a097c755234103a626a808f01d204ba1cfc3fd12fd0d9e26d815b0a050d3604880cc855b1f3442b8a2282831a5c08090fe8243027c90240f781ca37fa055c577235d028e2688423013a11649da845c805f048401780a3015603dc1a689830282222c156897b084250344c585f30dba1bbc431836709223e943f987f50f96421c2c0871308c61a6c34c83fb09460f0c1cf853b12cd0ab6090802f01560d344c180a301ee0504445940d131617cc290851b0c1a518c0ac8499261224fc1b7800f002e398473483ab00da322a0a0c0f7014600bc055834d13060484156897b09a210848e387bf0fe6262c64a91c502810ab607b80a3005e02ac1a6898302420ab44c5871524990d3607b825ba5fe4bda07bc02f015603dc4c183f9034225ea0c5d03d23d50506196890281ef186401780ab02420dbc00783730a42007428980f712f613642f3809307e903de4c484d712ce1214210834d09e502ae09080a301ee02aa089c4eb0225048e36e8d5a8157062c09180ab0146048400785210042146c0a08985055a257c077860d130e03942fe8e06828345044af40ab8242028c05581230a42146c0a0860d12ea1a4c2f9916f1cde056444241418282028c05582ad12dd050609080ab06de0dcc37784d704b611043b1903d028217c42e680890c9d110605186c1110a4904090425b8dae25d4921885509b2096a055d141001e00840778123014611040728121003a005c22986c1111a02ac04e8d5c88a70484290851b0c1a26342f98e068883003c01080ef0246028c01781210a42146c156860d1f8e4c240728e011c0e15cc2f98942855b136c273866c8317148409189770146048400780210a360ab40c5860d13021a4c2f980ef12b2039445688e3060237ca12dc4d706de0dcc81e906f0266465437b41238342048c1b7800f06e6008400b825b12fe13749e6806d1276018c07787e712b10ab64bf825ba28225620c5d40d05764714443830b11fa0b847058958828341bc81e813101ca411c4b741238146048407bc0f709a2123c21184f30fee43dc3fa85810fe632542829241024623540078021003a005ca0691c5110a491443941239576) (ReplayFast.packedGroup 6 0x1abc08581c91ac64d348968c8483171bac0f586e904f2358a009c36906720d1437584c7098612d447381910d5e0b1c409920f021e3f0c0c58e4902ae004c00c800b0042182c3e18407033e40140e18099012629d4395419183220da2176ca1d15e10b7e7b18df7022e32f20c8c6e904f20ce437581eb02233dec16f8f5081ef106c0c8836902220bb407b86c100e2038c414875920ca1d442288731165911467498b3506420e3a20dc19106d2044417686c100e21b448b18833092e1144594419186d2044417680f7067201c4078819115960c8457980e51bf506468a0819115890d2637486eb214247520c8c2e10ec103de1b4811100e21ba436882ed04f203dc0c893a910521d543ac879120ca1d4447a80e302e605c413791211b6e087c6de41918dc60da40c8830902220ce4712863f04be1a8c30380f101ee0bb4360834901c60b4c1748df1211628dc51e841b147106461b48111067238943748607005e428482480f70c060bb4360807109ae0644414875920ca1d442de8a3b0e6229420c8d23f0a9e076207bc36902220ce47128607005e1a8c1a286e90dd6131c0c890492142239c1af863903d60d8407b86c70132055c2a787530e550d261b486eb03d6044419c86e905da09e41a48f5d05ee3b923a9d259000e164a2efca1d145906461b4811106720bb437188d706420c240b8929f03223b0a088c8e70dd2044413c807101e2177c0718ddb04de38ac46045df8bbe01c426b87a9064e3ed409d8763227250c43a945df822201c407885de91cf1b8c18448c198c227323d4c4c308021ba443889c12092414436345df8dc612d434485df0f5226e44e089c505c2199c0728dec8f531ea456592b515e51ea68a08ac5213a0cb45778765144243dc8048ae08bbf1ba413c86e30f12038c2ef8107165a29bc50e47898d124e140718de11bda0bac4e9411186d24edc30183370d5e1ba43d481110f12067c085478986d20cdc37187888f530da419b86af0dd2431c3578369066e1ba408593b70c061b8c009819f0f130c2494f471d938a45044e045bd81c60ba42de46c59d3e0a1474b4661a79650f44214369868a19841b446a583320b32335d2b900e1198607186e3060a51122ebc26f01c603c46ed436986d22b5c8608ad486d30d141b486a309362b5491e8a1c8b1320a43ac90f70fc643721b4c6e300e20d142c480f101c60da22c4cadb22822b52200c371005e02a43038416878749c49bb43b186120d821c5c6e90dc6421453c868c86931b8c1848f46858f0cdc35782c685db4edc303818b866e1abc263810f058e055c8fa8fc2825f29dc82040f788e629dc81c40718692062c07b80e300e21b8c1d8812f1412041c59b83371c4a0e2c5e4412f878601c40c580f701c604bc7128359288904be9db80e30dc61b44200849705d616242eb80fd233a1d2464a87a9012a0bb409c812e8baf1b8c4ea878514011626375835b06b23d7c5118f108803038c509810716810f0e03893b7031603dc37184b51fc21404078868908e2120c394830b07860bac1698b408787038c1d193851bd90ec60c580f701c60d1437184b516d6278c0ad8fe116ea0e2e24b82eb2725062e03880f7068a1b8c0c58305241e1b8c3748279162e4f944ba418b8d8203dc038925506721b8c712818a858f043c164412f97562c9c3c489f680e30d24371807101ee0b1c5d986e312fa25fc38e87210dd2131c24591a1025e28743ac8c950cba43dc83185d714122cdc08781570d8e042c975859725650b1e371834900e203dc0c5cbc9092e0b1c5d9407181e203dc07183450dc612d40388fe10a020da4883838a80e312d437186e901ee1c8438e818b00e203c40718345076224ac496928706d10ec627d871d0e421b8c360838b076225bc4b5928687631b0437184eb0916468450e87590cba1ef487b90850d8a175c74289050ada1624590933107610e2e371838b1f8e2e1c4198b96871712541c58a01058e284a1c5c0e301fa1a9488b407181e2038c27e849909361a246f48dfd05d60b4c1488b97168236c4031810b00e233120c5c3490dc612d420c818b07160f0c27e8499084a107c5c943698d120da21e1c6e3084a2f121c5c18b06921b8c1c58bc50dc625f44bf834516d603dc5d9848b10662f248d0875921ee175c59b880f08562e321c5c41901ee038c1a286e3096a13f424d80f10d1211bc241849906d2106407186e309861b041c58411012a0f0c507842b13dd0f0e07e87a90ec61d9481e90f7025a030c08e438b975210ac5be418b869203dc0718721068a1b8c303818b16b22e9436089f7015e026c07883271ab1062e20f818a86d30c145e78df4831710641a480f7068a062c1c584190dc612d43608a2123fa0da45cb91b9170d062e41a86e90dc6130c25a897d03162e321c5c6e3096a2d3c5108b6a86d31b8c25a8a091442107c4f74349a4aa03da0c5c8c1214103de1a286e3098e239c56e88eb11d2261c1a489c70d822bf4268818b021e055c04a8a190bd2289c573880f160e03dc575842321d21fcc3fa87cb207a160420083ff07160f0c57a80e90ed221bc330866b06d103de371834515ba261c1a489c70316131c3608afd021e055c50c8a2715ce130c1bd8407160603c457a842d01ed289e37184290a0a15fa50cd3b703171b8c56683210dc61b0457e88e911d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4378885283c3177c37f870506ba0784511882f036228be76b81f91a5d288e5118a29985a30bc2df4a23836207fc5ef8bdd0b7d078637f87010e0a002c36e835d06b20c044cb89910656217c0f080871f6e267417d846d145244e48208855265e28ca4cbc159145e141421685e3146121061028d2e8bbf177c19490b506ba0d643738a2303fe265c420807f1fb5288e796820503f6292c0f78ed08bbf002c1ae835906021c0c37e8a23065228e42ef81b1036e308c7968cab040a463c52545df8cba177a537d2910ea9292e4208d2694773cb40fd8ed0932f08044cb4a39989208046124a2386ba288a005c00b146f0c040784a279a1a3a2c0fa8e7e93e71bfc95e499986ba30d474f8f19187207cc4cc8eeb036b1c1437f85be834f0a440d88f4481b73da44f98f9680170d740058a2700ea036c74f8f19036a069c0d98ec1259e32d2513c00b14321c041ae8a2701c645b46da49858406307a44bc985112d289e66d92af051e266469148d78032289a06dc2e900e9002e1808a190e061bf451b835d001601d443381b1037a304c60b918f1921002e1808a190e061bf43808a3706ba036c141828f11ae222403f8093001631c46f148d783c207cc46b40db8602286438186fd0e0228dc1ae8c1310ce36d47568c17050a07dc7468e7f01b64d2a51bce9f281630d461c8c711f46289e00580929447266478c4a19a7ea27e64fc8291052636d24fccdef052a3a7a4f9c2911d55274e2878511209a07b24d0c1ff04063aa24ced079065923a64748f1293370d7474549999ee6080474f4853821e214a4c9c9931d52265e0f98efa932707dc8d449878a9e49fa4bbc0091f4619fc4774975a33207aa482d01503d123ae1538dc291d33cc41438f0a91cf4b0c77581f303ee07d474f8f73239e34f2470c1c7151912e681c944684f309e413b851f230912be25784b90e0d235e460828f1b7607ec6e948c1a5f63b3244bc0db099122266e28dbb0402369a438c0411c3d219e6eb92c3051e0a4c745829f1e892196048940490a308dc06380bb19a921066a782011a1120a611b92af040207fc6aa480f901e385c0f981ff1c6a07bc67d480f800607bc33648079cda0d747a04789885a4a6c7d2453d858a15943c440318a7a00c48eb480386ae396a3eac5191ffd1ea6426875d02591e260ce819f0d5e4fb23c1c109021e055422091711fed1d8600991d28ea31a8c00987248dab14d440345b1863e479434c869b08c21b4c27184d720b221444bb94650ec641bc3e488890b6214d410188068cd319a436a899a8e3b0c84a1846d58daa264a168c30d2242262416846d5899e124408086d5133a1c7487e89a08e3b1244351899901ca47ac50e8759207a197487b90650fea1b2408e91bb09e612741d489968dab040426786d710ca219c34b937720960b843f987f50fee197c3328fbd226e1e4481e906f0fc643dc06f80e10be21bdc8df907f06420bec16180790b661a2e024866b8aae475a334c669147a430451d466986464e1c3d68a508c171b5482f86f68baf126c71045a391de3a2476981f91a550d461a8879d0f4a421c86c85a28b7b43dc40180dd023d1696123831d13e514ce81e879f1625114614182871d5d110e1ab82ba87af03c444b82aa87170d6415d4369967e2cf2163c30f06420c9c4e541bb88ee170c87a417d8a6606ec0be429783f2302a137c44307be0f5c236418b800633ec71a81f91c2d04fe2a281d10b49042e2a583e681ef13447e7812c80e340744f3401386d2004c038833722c101c6009836900e2235c19080f711c2440c3fa903d23d6237207bc6c110e21eb446e407180264ea40b7851502ea1ba4371868d0d15004e009866b0215004e08580711c560da400980f102161b8c07180f70d820e2c9c2912481ef042c071836900260cdc07b807109ae131c0c58c6113f62564163810f04da055c88f80950eb21d6c3c18745027e48145d8880f1701062e6308bae802703c4085801306d201c413786e904f203c41b480710dc61b043c488c10316175a137c26f13f621044e7426f81c61ba413c86d106720a5c1378c6116510a5e6ee8dcb06422ca43a8820f0faa1e4417e418b896a3f841ac818a827f19a4175829682170da4085813f0d82004c078845115de03941258dd688a3042c09f807109ae440c3fa903d20de47ac228413f86d21b0407b807109ae2be488187f5207a2524098410b802603dc1b4810b027e16f44e1413f827e042a2dec24b1c8a0d64793413f80e203dc185813f09ae1eb409d876320de11469e58a5e827f135c4a48fb48217004c09f84510b7a03dc3719131021516f62de836888a304fc009832706d211442dec38b0835114638e8070827f04fc1d8c321064e26e209fc01301ee0ec40ae818b1ed204fc8989320827f2c044e2813f1f8e2b921d8c3690dc60ec220dc15d06c5004e371830900250d1617b92a685db507c75582831ea9004e1b4801306160d6c11b941306d1066626b936f1ff10646451934d1161062e24d84eb0d464a1c1c58e84826b01cc5258cbc821727e41764013802603dc13240138dd607ac374801304f20442009c3690026062c0ae86eb03d603dc37486af02164edc0cc81c30c2204d416484731c4104d61b48345098612d47e1801900160084049926d01321cac2a4813483171bac0f586e90316) (ReplayFast.packedGroup 6 0x1c04833899a829b09dc571832926922c22086c00b0602043429d8357021250340a6844104ee0e94105414d821a0d5c276800b0602053484d9099021e1e0c26284c7288e072c44b86c6829b05c40058301021a14ec1ab8109281a09dc63f820b03960ca436380030e023972086c301001605341c5846306c60cd40a788f90efa0434254438b829a0c0407881e300161dea105c0f115ee03946cb8d9305ee36720a6c00b029a118c0268363066a1c4c0f5414d801613b4180836307ce078c60d820b2072053438186fd0e024a8471384ed12ee23bc01a8c010a46203a105c00b06020f9c10582b9806a1bc4a0c420b8016224a0d9c8ef0b45053e0f491db010a053a0d3c69328bd05de0789068801705dc0d383250366069c18080f1068e02640bb800b06ba0d641058de711ba039436e899d05f627043cb81590eba06a4577420b83660c040788177056a002c7f5835905c2082c1c5811701ca2bcc1f38c97057232c21f3c03903a619fc363438b9bba0ae46dc420b86020d64078820b022e37ea105c301001626441ac8cc08367069c3c98176834f0e2c0bb82b506020d1c04c81a701c603c40058feb06b246020d3caf7105e177c3d689c882ef4aec0d9830100160e2c42f81771fd62cc44198b4320a224240b786c7151a15142c582ef0cb642d20bbc4dd07160c0400588df053e0f9c07188f104da0d640d3817703c636fc1758bbf23421d543ad87910eee0bf436887070b9a024410548df80160d7418088e1146e237c380898701c623aa46fc35d01c6237c0fa8dcb1baa0a1c6e64991807207140c248e18602002c47c88e1130e03c44d048e18602002c47c835d13220a9c085899911d223841438edf13a7080c765499186ba268438080e3132126864d08dbf1dd20a3476c49a19342371c1428ee093430a4c1438dbc90bf217c0d9499991f2344c474828711c126466e28dbb04063372470ced51a3a080c78148df80160d7418088e103ee26446f58ddf19d20a1c4c388de93231c048e784f091d723ac0fa81fd1ba523ae66f81f719d1237e6ea8ceb03ee473c70148dd9e2607dc0fa8d3890bf0ca4005835d06b20c0447c899111d6217c46e88df1ed2268414289871a65264647c835d06b20a7c1f389a113a626444cc49d393a63da24d0c8f91ed226844e9cefd0526370a4d0c99111bd0f9e1f38511269926660fa81fd1ba2042c7964991932207d478982931e6126467b482931e6235440fb91cf1f2123ae7b48edd050e0a144758efc91f307ac0f4850f21cd23c64e98847031923a647c88f091c337346e58cdf050e261c6ea48dd854e042c47481f711b9237e6e88ce703ee473c6fc48dd9ea63d9c1438f9090bf07d40fe88e90e023cb20d9d2bb10be08f40d9485f87160c0419488de83670d741ac8f32834f069c47082c5053e036a0d3c6a70d8e1b3414f8473288d036e35390390599002e1a380990016036c42f81b303fe069a42fc35d06b20c045ff8d528cb717747d890f50cb5069e06d835d06b2217c5f18a4b17ca06d206dc00b034e036c4158bff1e0a080473f482b83e607dc75640db834e002c06d820f0fde1c04382838b0602306c60e8f0713e637241f48f01089e0ca457b41a7801620a40d387ef03e607fc68f400b80160c041ac835d1322354a005c00b06ba26840ef835d11ba26446168c2f105626624d0c35d11ba26441c589971dae089c7a1499b86522c22415c82b231526665178e8a932f16e431a900a9323237437f870506ba28a246ec35d1e820d7446e88411335168e2d18991040a39ca4c8cd0103f6344246ecbff11b9237e19385df139123761ae8e8b1dae07ec403486794763a1a429d2fd11b920be56785df1435036e1ae8359105e036c77588df1ed1036e4c8885306ba036c7a282a110cd036e4c88853105e0d644cb828f01b6083c6e482a11e0d036e6fd82a101b5265e41783591cfe083c7554991905e0d741ac865d01b6264414892ac93230d741ac865d01b620bc77588df841e3c6246ece7703ee3a6a429c82f06ba0d6496188531eaa083c7714853868a3aac1a282831ed120be18081e903d6006428f827d08ae1b16a0586c51b6906a6268937a834f0d7451388291826305c0da400b87160c040d481a7001629a41278a348e87197482041a783520d741c583010e86069c4298091105e235c39c88dd18e229540758da91b9a0a446ea48dd91ba237c6e682891e11237e14782831b9523767418e811b51214e1ae8853034f01d474592c31e32219c15081a690a705e41748e82905f3404691828305220a3c6908d2d0542337a3a1c1a906020e2c53485df139228d41ae83590e8601847e38073064e32aa3a1c30103520e2c57f91030fea40f48f58af68bbf056457f85050832108c216842915da2c143a18ae883c3197484241b386b2303c606835d1a12217c0da89a083530d640d483291d5506a61a3809900161b741ae83590602177c382870103c206a44cb8991065606cc0f98c231e6230944f98dd1145a0fa479441b38602022417d87970eba04cc26a8a2c8353177c0f090190dfe1c140d481b103e606cc60c8c1b231e327a0d4c5df03c2002c4cc835d035206dc61786ff0e021c141ae83590602214c4178c23231e32aa417c325065620ba429c705060224ec4f9482f87d2193c75f8caf11be270456288dd009a)) (q (ReplayFast.packedGroup 6 0xc45b0903705c21a5c8df907f023e0afc16185710ade009c06f82710326011c33b86d70dee0bec2e781e523ad011e26884ef09be209c285872d0b5a079c3708077078e07b43cd816517f500c635a857d02520fe488187f520de1dd481e87f30f221de43fb9219020212443c1828109a213bc26f83211666244448a8b5f16ca00c45b186d70e9a1bd437b942f05f6038406f85350b9e09c40f28675104e142c3968553032a1a7c023838d03461f1c0b28bf880630c8426e86e30d022a2438385e90b9a1fbc13581330262078c0468731047e037c78382330dbe1b841038195032600c2094c5cb0252440c3f987f50ff232548378821048a2cb402e823110162732122c5cb0252440c3f98c95065a1fdc3c89255068e134419082450d860ce43c088530b7a198495845bd977a16f42bf82e1112d214e5dc9431155116f62de8bbc8f03214c579424589ba50343c089ac825304a488187f3210e091402e87d91661091688187f721ee1f8c3f9913709a2040490c8bbb177e091419082e10d2e46fc83f8a55058615b402d818f0b7a077411b941e8f030aec0a6878103c638b41ad8ee51d9e0b8411f8bb68b97172c02e91030fe61fd464a908720de418c3ec89cd1662202ea068b2f271629c22e5c80b0d46495488187f3192a0cb444c85cb22061fcc3c88c950d460d1c19086c3067242bc72f86d1264a026244cc01313251e663cc873090174864342c68517751fae5e09431155d1a164628aae8b9713743718301232115f62be87ea8927448c33e86850dc613ac12d85e309ba222c98a90a108ee437c44d83cd0b96124c26447eb89a2440c3fa87ff207a1e9c589937b04d51fa6a18898904751e0e92a8b3b15a904a6094871c8e630c8499243f987f22c3a2bec61909a213bc39888cb0f0613d43fa903d133a13bc46584d109ea1fdc87b87e30fea41bc81e87f30f2244dc140810119ea226481b923705c21a5c8df852f06420afc1618271032a15f440587e90fd619dc36b937b0dee0bec0f385d491334dec5554783933213bc46584d109ea1fcc64a81290e3a0cb492a878315e60ce4190885390a63da2398c4d10e62132c4cd91030fe61fd43fb8c950f2240f487b8899133b4dec53848998d46422c3618cf506723894303802f0b0600540b8800d113201b4980499b8996186426884df133623dc4798b31165e440c19486dd22521fcc3fa946708c21a6434d906f26f6182c81786d50ded266e26592191782440c19086d70fe61e449928aae8e6304a4398871d0ea250342ca830b233e220238ed25515ed1b0e19686c30e3a26b24ccd25515891cc60948731158a2bdc57a86a300264e1c4c9d0af138104a692a81288e631cc45978b311c561a8c00990af0f0526462ed941a92ef07ec7a049758a8a153c3654943a2122f024a0c417005d24267f186c691fb131c80f4591887a16420aac3010d0240e40aa4231892203f48cf91f311fa086c1188aa1163923f624880fd23e6490404a8fcb16451b0e1968a008d2b024409641558d4e320c955868126221b1c1af82cd093a49e48674127821e0cd435382cd288e426c0938155113a0d8c6388a3e84b3095c0488d2281ff160c3a8405f85e20d543d090f70fc61e7c837903d09ae1b5c12c865f026217c437b80e101be022c2e780ff0cca1b0c233869500be409a07fc5710ade475c02f80ff204d23c616c8e5491df4dec04c48e18122353246fc13b1f7216c246ec1e3155d1f164528842894f492c25387c48157125403380aa918317d42fb8bac912f08fca0f48679286250242fcd4d1f1607f477c445188a23d3474b82911eb5214e1708ac488a3114474f828b1ee920ce23784710ad519b6793866d1df1085610a8ec7041e3ada10ac20d042a3bfa417c2111df106c60d88e9f1d1606f464841b1905e32d40d88cae905f06dc934440f86e20dcc207802e901f0c040848a608f07273439889c08f031fbc9fc870c8efb22845ff88d08ef7003400f80ef264d1c4e07e87039e2a0352355c3270652282a33fcf251a9607d477b466d83ea353232dc4c30c0a0bba30bc8fd0c2e196c0fa8d468cb73bd430bc20303ee345a2efc2931c31168e286850f0c2d080676b82011e0914ee73f882b1d15041e0718106874b214c1d244a983d207ac00880190a2e147c0cf827d05890536221814c88c701fc9704441800639421d2c8c11d050e2e4c98866821b000c11c810d1c7d08e60018e34821b07cc70b410980160c040f18109088608e40868e390e0a0e2a11cc3010016042422181e315124a3c0788e270006364c11f82391c6a03944a48701247e28b2086c1e302120c0400586e31c721fbc4ba87068213078c084800b060204340a683571c5e1fbc47c8bff1cba38541028cf8829b002c180814d0fde0e2e47c820b97fe054e0a9866d1c2e07fc67d41539c1a4e74679414d83c6002c71c410d864e0ca44e44109801604241ab81e3021a518c239814f24cd0436180940d021a042419a814d16122bec90c8aca829b0c04a068109066a391ca2f940d00160c048148ace82534864562410980160d8c180800b021a0424a06820b02a60554094810f03d2053472f420b821a476c180800b021250340018e5f029a0e2c84d810f0d564fcc3c0803d201e082c0c5438ba3b6002c084940d0602053408787830d56403c0e493430417) (ReplayFast.packedGroup 6 0x4be00580f1025e2bba0ebc071004e2ebc4ac8955055a1644a1a89fb26f61d643f190f703ad0ab61a4931483af2ec44ac895509d6127c5c09009211e2ca452886af203e043c2c382cd097e0e6a038c347065a075c0388099223107860f0831880e30cb40eb80712576447426c85010a06120c20c843115562a3c54d8aaf0ae6018c96a82ac80e30cb403886191f8e0c8c2eb9119005e0d641ae801486470cb47e384d90d82075c1918503083210c45478aab135a2a6c2b989a686474aec0ebc32d00e218641918fc70bae4464017835906ba0f1c00ac49b250e1a8c53c80150a3a05c4006816f0d9a169c03681d686470c8c1968071078e172c084830101e242aa2e5c323046616f45e081a717790f1e005835906ba056411982570b7a3ccc500832b17810c8e038814d06460cb47e385cb177a2e1c80e8b2e877f4f249b686f886470cb426c80710c321abc19b91d3276e1bac19185010a0611cc21893de86470cdc360871106ba2074191432d804e01c455383bf16520f1c5da832d0dba1f844078855176641bc9e443c7954e0f1ca068109020e27ea1e3c6c3154d0efe0138071154e0efc1e385cf176a1b74a1b89fb024e2ecc3e293c88b9f2a9c4ac8955066e47147128bb306120d8c2f486d70ba64f24945823710964d1c410829d238618b21e3c027154e2ec41e381a717690f1e01385eb154d0efe0138071154e002c2e742d3a86a27ea097c0e317660d6418c8def0cba4d9c4fc82d305d22ec45948a5110c2036a088c12d01bb1d0406840719cb604441a3809902b2095c06e82c5025e3f1c19389cd00e227fa097c257058a056409783270647280c8e291d314021b442de412f84ae0b14195812e858b3c9c1ad8f7a825f05640d389fe81bb0d1c04c811104ae02440ac84d91f8e175c8fe8f271a9a00bc20c835b11ae0f947bd8f8b0ba603741df812f06462cc447a8679165d04be4409287140503761ad802f0936056430c90850d4e458432e812f0d9a4a1c2b690cf078e0b1406e8a6318e1044601381108d872ecc36b879927911a163c887308cc34a3c094d3f9150d044655381111652396c0948bb502ba50342e74111954e04445da85eba38a173e5d985cb8dae16f626b93c90b5b21343ae937a822304442becbb1034e2a9a088ce5b0afa2ca45538129176a1a8c0ae8091067242bc6a68e250dd2235c947827f022115f655386190d4e15f45da8337238a2ecc39287510ba61bac7c592790bcd15f655385538dba51743ec44618ae60f261c3824b0e750efe192832b139907c619b85ea823310ac0f840dd8232037418c83be878f2e245d089a7140504661df8ff91bee3d8c421884d022e046494887c113e246bc4f343bf94022e1c4d38b9e871b0ca47bd432d976a1e4c59442f381e244fa131cbc123962ef2129cbb9061e2c4c36b898905f1091647e881284730244129937e83272aac3f48bbc82ab421c64a9063032504a634e945e808f078c11c403193fe280c8b389da804f009c01880470252440c3ff87a70fe63254277906302aa50847e889da82ab440c3f98c9520c61abc4fe8b5f021e0cec187909328020bc436b8bb720622ee2094d1030ffe1e9c3f99087025250843ec8b6482532eec1318b5e808f009c0188047066e4714357834709a2440c3f987f5192a1e4481e906f20c604a408782c904da055412286d70e9a4f2ca1782fd041e08943c4811701323952122d1c5118a15fa0aac0270062011c8e291030fea40f45dc874d0be202445e9412993fa28049e589ac808f495488187f3210e04a402381550d0908fe1798f6282ab1f648af8693176d011e88187f3210e32548318047066a043c3c8944704da0554119823f285e0bf419488dc847f2ee43ec8bc084671b7436b8bc082531c743ec8af0808f280c3ec89fc8063009c018804724aa440c3f987ff192a1e9c09491030fe6325424886af20c608cc11f830f08be0bc44b189ff1116043c19d8bbd0dae500211fc23322061fcc64a90630f221abc48989db1116043c19d8b630dae0b2413682fd03c609aa119d25509222bcc3da8ad48253418c1198b131226245c09489da8467004c80f89c0808f13bc02388cb040f440c2688077040e39d488682f1177d081e5b286db16c1011e02382b5023e440c3fa903d09a204c406f87f30f220a0426f80770fd6421c3c886dd22be1c5c17d90cd05f2118434c85f903ca09cc3cd83bf0791047e35384dd04b6047a023c71d24aa440c8868ad480631344018804722061fcc3fa8c95207a08cc831820684671abc19b8725098e0d1c4778812840f4dec4d64047a2061fd481e87f3210e1e4464a804720c6064c0878335040e08cc5e085f101222aba119c4d10652457c36d8691177a08c6164826d285d081e19a810f068e178c1809083136a1b9c44e81570132401493d4193940616644ff404789a21c7492a88cf15e500c602384d124aa440c3f987f5192a1e4481e819309960d1c8318207021e0cd4a23826d00620ca49bd8aae8063397ca1780310131081e5018a01135a0ca4a1841938e3a1b74194932514bd04a619d8582823f320c3db868108e60b2c4844077861e0ca45b24047866e4cf43a891610c0e00bc2c14031a64a1b745e0402789a215f409483f90f060a0488181010fe61fd43fb91370f2241bc3f190f71676244448a8b5f0642))) (q (q (ReplayFast.packedGroup 6 0x6bc02d87070cee294c2e6882703ba0904396823703ca0234104419580be00c45db916913f900c6018805f00e20b641248a948063017c01d8031165a0b4c4ff918d285a2efa018c05f05e2046401d803104460d543d08fc721ee065458e422384ba136c377918d263e2c4c187879d0f460d4c3bc87cb0e8a20845c4843b019a2e849dc8fcb0bd2025411a81e304810656178883908ce44ba018c05f05e2065402f82f1023200ec038815b04ba44748bd803113ce454c1858352832b45ec4e6416985e200c68bd80308233017c4658119176e1ed45d7411980be009c5d882f112ae254c01d86ef02322ca4080869705b60c34556879d0f421f3407080df226e1e443f190f7057e0b0c7d591bf20fe09c42b78571009219dc413872d0a16079437082fa8233009c02f8bb122ce2ed4178917b13f6463401d405f80be01c408c8b0f16be2d84038901d065904660388b610076017c0388b5f02d201c45b28b5f00ee0464196416980e21b8c80f825313b5017e0388482807700ec191805f177a2edc4b28961165a028608082d909ae1b5c186912705a21e743cf91370f2241bca1782fb1ff21bdc13885b30ba219d4413850b0d3e0654161405f864600ec02f895b12ba2ee402e80798d2e040426b82f10dae449c1868aad22761e743cf87a101c2037c13891370f2240f483787e321ee0b0c17d85f11ff21bdc8df907f009201e433285b30cd5017e191803b00be2cbc0b48697020225b44b482f1092e0c3416d8aad0f9a1e743d080e101be1de489b87e321ee0b0c15f86bf288646fc83f804904e22e1c2b6856f0ae2016c33b9071104e2e7c285872d03ce17b40508249046905a659d8bb280bf0c8c01d805f04e903362fb8425013e18bc1ff80cd0b9a1f5a02fc4e505e21a5c08083550f3a44dc18a82c30f4243dc83f805b0fc646fc2b68169203a1e7c81e87cb0f221b5c02f82fb0be20db41b589370446030c83883fb0b0d139647b88f300bd09d626b832305e209d427243f987f22ca2191c0710646120e0138b5c864701c45b0803b00e22c3c34b82e116be20e4196403b804e01c401d832309062ef43698bb709970c4c12e88d4890701c401d832309064c7c5dc448380e200ec2d2832386462d8a196cfc7168d0c8e369848284a701c409b815b064500ee038825316c62f045d98bbd22d20bc43578a01021e0cec1cd803b061e3d92131c49700c6457201dcbb916c609744b5896f085610945c38b9f09324ee47e591890c120294226844b061e00ec1348c2284a71b5c1298bb70b7a2aaa129c07104a62d945dd897112e6017a129c26300e21abc265832d13fa043c19d910b04a50cb612e84e509b215f419d839b065a161c212830f04ce3caa196c25d09ae1b5c589830f0f3e4dfc83780890659161e4a2894700bd15f643f888300bd13964a9895700bd132e36b807109072d7c2de826a878f0b3466281cd03923cda1cdc2450676043c357843b09f6407c90784c71c52287a1a4d06f065b41548d24263826e01c40ad826316c20b4c5db426384c645a45ae8323a23a262c5a342d386220ae607e90ba84c745a45af41f194de17c20ebc1d70bfa17d45cd41d7a2222eea0d3c7550f2223fa0aac6c70d421a320a6c09d070e107c92f413588660bd476d865a825f48242fe809f0e2901c6097813514fe01c488c8bb7029a2eec46489fd223a2e0c26c850108e6018c6468aa90572024467e4135825e01c40ac8135034e3f1c21f834702aa0264048832d1a9a453492c41a789b227f407e916f23961a445db849b1f8e175c8fe86cd17062e6c20c856d134d055609a812f02b20534038800b034e42b495d809102aa17c450080fd04c505560aa8754834f27f45dc929109ae1d549bd8aa8826b04bc0ac814d00e22eec21f8fc71712018c09a832d197a453491d4135829a04bc0ac8a0300164aec1199434825f009c0d38aa7025e009c0a68bb500e22ebc0488d4d11ae04d45d984dd0bc61c347f284cb0dca261c0788aef04fa501a09ac0910be21d543af9087109e1f847fc8b290cba22ec91f813483630cd41af412f825e009c0a68bb500e22ebc0d382d309962a9c5d984d7036227ec36e937b28be1d7c34e884f16521bdc19a84a3000506c636e832b249a504c3b1876b2272217417d82130e2d069e013814d0afa2ed2097c027029a2ed40388baf025e002c1ac835d17662a9c26b81a726f61d543af9087109e1f847fc8b290cba22ec91f84b914a201cc14c81b0834f009c0a68bb5034e2ec20a6c071029a1b0419181d70d8213647e3834913fa2e0c0f8849b0bae47f43518b9b083242dc4d343499f8e1b0421f84b3015e0cb67c38d85017e02f47938cbd04be01ca0f8c6c113fa2edc7b182e103e20172191cfc709b24464280850314fe120c20c843113fa2e0c5db8b9b01fa269c92091ef0d7213920ebc6c10016075c1ae83591f8e136421f907b034211c4392872909861ba4301823f132200347799150847f19341f6887107e5075e4fe8bb9287e2aa20a6c027154e009c0388baf029a4ebc5d986d712b22554a1a89fb0672075c07f8bb083af4a7c11f8a50829b009c0eb814d154d0b4e07890ab15dd053616986d7029a2eca169c32306720b4a191d43513f6128c6c38a971651075e0388027175e25644aa800b06b20d745d986d709ae04bc2c181d7154d) (ReplayFast.packedGroup 6 0x3fc9648a0081ff4b24442887f1102220c88194150fea280c8378a8301fd038605089fb17660c4426b895312ae25544ac861902761d8c3b5906f10ba16c45da90b301fd02ae0c980270326014c4fd8baf062203f48548255154d028601389fb082a2ca2029c19301c2014c98b80a1231a298c856824703ae0d3c07886a7093602ac07182e515921b346e68b8903aa018c63b41d795e219cc57b40a1a15a4c5c82984ed01421a8c2fd903115121b8c1858149028a052c48080f103ae091c26d931709360d1c07182e506961e7c3d0903d21ee04b408d80b500c62fac21d820f0902170c49a8e1c83af2b1412382d902020d2c3d090f7225e10ec57040ab88322eec57b8a5501c60b94030811b0e9e16ac218843b174202ac5c440a1a62e028498b90f100ba0c4c12e878f0be610c459140a197762cc412e830d05b204041a587a121ee44bc21d8b8880a7064c07080a1215a0c3c1238bb903ae2cbc0298bc10466132a0ebc2d902020d2c3d090f7225e3f1c5c340a181c242b40c980e10142014c0eb823909ae2eec1198b1304ba0c3c9bf879f01121364218834883af075c11cc6d3099625744ad823883af075c5d08bbb084a08cc1df8aae8143038424d8e210326028438886d3063a075c19140a18326038424d8fc72056028420c805d16462cc458e94290ada0f22050c19305b204041a883550f4243dc8978937126602821a8c10105b22e0c1c9940e85870e5c7ef40e18326038401383130dba2c4c3ce879120d908e618984d704721b7412382c31626132c8b9878f0d361a643cf85f90daa507216bc31d05ad03860c980e106a20d1c818833b07f20d1c0b288f085a318fc7c342318c0e2a1a070c19306a2064c0138193068e0b441fc80e104610b460c9830d05b20404168849d07322e02168c19317661b5c0c9895312ae25544ac80a105a22ebc5458aee869f038c172831d230641dc1a7846708b645fa1d7c6a70d950e261108ef887030884762436b882200ba1a9c17324f508c63518193068e009c5d7895712a60d4ca10830f01421e741fc8791021e0cec11840a1832602821b3c5bb0bcd0d4e0138bb286a3009c5da434186ea0f041f64195894240d40ca432d97fe000a191c24715250c5632e91c085e3166c24e92ec85cf03946fb42db835a0fc216bc24706a10b4e3a18a1c85872c4c819915e857f158c35942af8f26017206ec0dd26f5035608e80c301a90a663de83ae84eb13644c1427188624782129c48120464d52126c0910f524f2211dc79315f908d66ff8e070c46375a111c5f5063a1b4c1a0420f89ba0c0c385420787020fb20f2c671179106be94782990365065612682d6832714cc869418f89b210c48d2417f89aa289482d886e82db072c0b4c6af06764bc20a6c9d71ae9046604680fe822b0dcc20040ff8d8e16142c7904921c648b2070c6a3021e0cec9cc920f01fe181c01740cf81ca078c44440c99f9a4dca046c175001a007c0b780ef055d01e68718a8680ef4994057405f8cd2267a029c49b0d46043c19d8a7b27324a1a024d1170856045201dc053007601244ff90c3192a1e7411d8aaa809300ec024849700a60bc48b4845f13f50126029803b006201c40b4807100ee10fc1b3403b80a600c4038803b061e01244658bb1040e017c8c68b3b07f1017e5d88bbd24b64dcc36b83f9021e0cec3579400809301245df84b3173a017c5de918d212a2cb40b68b8480bf0c3c12384b3173a027c9118b8500c6107c067873f0f2250c455540498dba012484a8b8500c6091c187907b08de2aac99280910f2a1d144e880c9083e02547ef8b9c80930c3c0c9403b80e200c4029805f009200ec8c6807107f2014c18a80312256255417891270f9a124c577403b80e2125c178803b07f2043c19d86af061e117c1a78bb30f3a1b5c9ff403ba25600ea024c05f00f2091c84a84db0dc6463425982f1061e0d2c3ce87a1226e43dc53f907b08e244cc87d81450bd211b41e08049126a2c7424989a315c1012612382f1061e0d2c3d090f70f3a1f2c024912f1646119404f840280f3017c03bc24709660bc430c830f06961e743cf87a30f4a1e4481e906f0e8a136421f922300ee2e7c5c3809f00c6107c0674077861e135c36b943105ce17c437b82fb0112023c2e681e707e60fc40bf83c1035a305460887e480bf0c3c12382f106961e7c81e879d0f22459c5579325094a4dea029c03100e22d84029807100be2d9403b84830dc601c44ed84b3212a0e245a98b470d5e053203bc07113b6418c64a87f316c64ddc5ae815b14fd017e03888c913b5014e038848300e2017c01884b316a613b45b0809f00ee2c3c087833b0d5e483c80f85e90bfe12d425f84c71442204c0ab8b4700a64014a018063083e224424087d309f61d1c6528cbf041e033a03bc4b316a6027c03b9223168d01de27084972012107c1c387490f9647fc0a0405f80e22d8424b805f040e2d7202fc07116c200c40388b6500ee01c4349826b0dba4c9489c8855087e41ec904871b08de4e52024c2f120120c349af403b92a6255c03c8bb28063017c0188bb70076459c5dd403b832a017c0188bb700760464371901f00ba1a5c08086e305e225744ad84db0dde0c3455682db01c6038406f879d0f3e1e8489b87750fc643dc16182bf1f5646fc813818f009209c432e856d0a5e)) (q (ReplayFast.packedGroup 6 0x1eba0dccef91d4e3e2c0fd821700ae01d20cec2270589015e7b181b70372015a02ac053042e01542c481c308d209aa02acef9042e0154793819d25660be20cec05508be3c9a02bcf89259e32f202ac589042e08a42b292c52566067c0ce8d8500ae01547b18cbd00a63114621858f14921614195458f997a18fc05e8f86845308a477c432b83823e22114cf8d1cb6089c114832b1ef516267c58ef900a63a9c0fd826a8abf01440a5934e8433052c9bc416782ce086465445398abe4b3402b85388b0f070c8ac850d25a116162a288d28a5b2a0496d80110905121e0e592cd08cb001c8e842179d8a1194793821708ca121c793446581f63b1410f8ef9046e11949098f8d045a0d2a232cd85045e4a3c7c640358a5a3fb47ee8f8d008200d4232421f9d8a08dc10f834a895720bc793431780fe2a0210cc4ab1e39085e10b8219062e36122becfed0af703046a64571818e3e1a2b7c64723790eb604386132042484c1d6456b896a1ec22b1c4b5242d15860298a488aaf014c5b3453980aa234a299c5450e6514be4838c308a17170430743ad8ac610421d4c3cb250908ae1d48f7f075a32da110c22b04410ea61d383a9197508ae1158d6b043e35ca115c22b044a3ad2110cd811d86088477644fb9fee4534286818889cb06740cd850d000e0622270d3f90e45132e9fc8726895b171492844ab817a35d2253c5590ac21b32250d2dd030a062434186c687c721a43f6416782ce32e405f8c6c87270e4c0ef437780724b92138c27108de388216ac477097e1c8a168c46f08e215ac94141ab988230ec2278bee832f14e491884aa82cf031c05d8d82805307047b140019fda3be40008cbd258a3b1411084a080030004753803f00523b147f68ef9044249646c2402983864acc6c280bd05a20992000cfed1df216cc0fd8029197a4b1476281ab258a3b142ab8fed1df207ec2d9852d044236140258593080e3e1c31285d5102220543b985c9101a1adc0b3857b0002065c16a8f62805314b4014876f0ee21ecc40c83770baa3e0431283e31f0d12962aa8cbd07ca0fa47c38f812456187c298894d06ed0fee3f883fa88cb32f42328f808627403c18944a18de23612246d1db1b0911969158377277a1192243c4871df1122617c92b307830f047934487841a3b12241c50d033d119630d92be88c308747c6445f87823be21fcc06107f110869158f88882b136c99b44038b8e4012200c2131df10ffe7c68d8507f708a477c43f980c62932195c8b71b090c4e1148d8485cb0834108821305c90c46189832b06222dca189c9df062628421e9cf631d4e51240db92c519790f061098f8c877f000c21043a3821e053a1cec4d51fa90e5e0018d9e86831114119834109590d460bb8351072d0e6601a91e8872f0e5c0bb805301e24eac6fb439782ee0bca1c9c03514f905de0bb839306120424181439381c60c0c184800b0bdd0e36084830886970b1472d42d9883e360a0bbc17706960b645308393071a29921c9c24121e6296c029834904d50e3616c8a611d72090216cc05305b209aa1a5c05304d62adc534834b04810df619587ad00e10d5681691f8869f45040384349a10a0bee32e8a1d00e10bae07193aa85b32b0c038417782ee12345308177091a26bc0bb831d091a2adc16c8335071a002c0938ab305d60d3a16cc177091a0b6217cc2111b090ba6031806114850a860a18fc883af0c2c17d4177863a05dc0eb8a608477039403841d7863a05dc0eb834914122f3411d86a7066a043c164826d01c61b74174832905f244e442a87d9178a37ec150923e85d308ec52b82e9069f0cd4868434986960c7218bd2131f19075e18e817703ae2f241a48bcc83af16241a78bca82ef075c0bb8317138e2724369849b215a270c7e385d7205626f44df8419092a018c18d89b90d4e4214366865d0ada200493191ae86a301c407882e6862f075c0bb834b1f8e42b45078a1501c627bc03185d7062e27da1a7c6d3129601c21a5cc6100e1075e0bb81d7138a271c4e484d70cde01c21a4c34900e1075e071817701e21a240eb8e0882ef05640bb807086931a4c4564323883a0c6a18ec05304d50c6e24a869d0be60e1c25343178be6184c70390bd19910b6616c8ab6861b135c83042fb8d621a92172cf8d1456361211dc23b166d0b66539879314c106a63fa903d03510976004825c83cf1b840f382fa8327231c13a40538326014a15cc42b090d09761e7915084ab1094230424993220fb2029c0530075075e0eb944a8473103c1e9417d8406236a014c02902f908ce26a886e80a71ad402942238c0617fc303802f0a55083e1ce93528283125c0a041d78d6a4caa0eac0e7091106561be8c81017621b208fc09b0223027c4fa40ff80c6107c06840e180c60442055c4e90d624ec2050c37106e62502032c2451669014e03290ad00a60194367819300a6019405580a1063603844a18bb881c30ae44ae895b11be2eea050c0ab0636508c05082b91771028618d80a0815727f450080ab0446280a055c4d7061e0924a119172814316d409d4065814202ac0298193004e019457789fb01fe2ed418f80e305ca0e8c0708495046e35845c040ff92aa1652032c11f068e230c032802713f62ca452883170329038609d82e52295028602980a1068e057c9b540a180a6064c05580e10142) (ReplayFast.packedGroup 6 0x48e1298fc700e2434c3aa8759210e419486a8b9302462e62119c1590465094e1a38fc714fe056403880e50466018c20f811b0eb204b411fc0910131046e07284970f7a43dc83291af02361aec3b4423380e203941a38099012204b43aa8759192a419486a933313dd089e392872909861ba40098603047e094c4c8419389b23f1c27383070466089c138843107963884281889f08d611bc2388fdf0296050c89985790325089e02983ab00763f1c07283a900a60eac0ad803b060e08cc26c8fc7062a089c455939706161eb482e89d8844f0fec113431580a62d2c18a8b54875708cc1d5805307833f1c5a6840116dd0eae11983070782463423083ab0076014c1e98b0d05c2117a230c307078246340298fc716160b8401d845f8202014c381809104d50f061198fc7044e0f04200c03b07f710ac031805309aa09ac1f1c25701b90f4e21584f704c50f067e38233044e0eae0298b5500760c5607284d5083e018c24b805304d64dec50e88a70eb21aec96a422780a62d2c5a88b4504d6048c0488855207a089a119c307087e136401d874b0bc608cc3b48375062904be349812e87532d345ab887b13c10e2690780d3111e05a21bbd2012429013e0278fde833b06744ff436b89160394864812c865703945b240c18be646bc3dc87bb0f7a030481e881f1f8217c2189c48b01ca047217cc5cd1fe10b9624590d301ca432206ec09101b90b1602989d8852f0b8402e4227844e04ca129c5150a4e1a1c046422b902e1d32113c4d50061089624580e521921d3210fc0fd153d086e03189ec8423039426b8211114e04040318b0a842303948ee8a24841b1a5c8cb41bf85360b220cec4d32795031628b85190dd903062128e4e81771d643af9065109e41541a04051817e031462b40458186334201ac9f5083e27b2014c0fb000332f4000820d006a011431c864504be190c7c68f871f1200a403a80bb1fce014477c8ea703f2087a05dc0bd1b0900a601a8001008a190c7c480291979011601a8265006a08dc1068cbd000202ec7f38ef9008a3e340ce8e5a808b00042dc90e5221e0b141158f87238a1abc06180450bce1c946a6801300f648bc99140bb9b0a083400080bb07f63e3205dcd85041a32f400085b90aca0b1430883e31df202ec1d482252866068a05dc00107ca0caa01ac0351f1a094c05d4035806a3c9c65e80010c6e15c205dccbd1b0a02ec793403580020834108821b1f1a3c9c65e80351f1206fc060821f894a353210dc22b06bd08467938d8508c23c9c6c2820d000216e42b2821b0422183c10f8f7a806b08341138f8d006a094e79380011fce100201acf8d006a3612113cf2700020d7c4cb83370fda0b9477c421f9df20cdc3f6420d844e08340008fe7043e3be2106c2271d8a3c9c000820d1fce3be2113cec51b0a00043f7838881673ddc7c282271de101460e18ff70ad2145c2a5818900124acc02880b30bce19148f080ac8167070c2728ff70ace152c0c480b300123fbc8078051052e099432284fb015a0ee40878605093e12f4129422b8b7215943078337221d070611581c0858b16e480b4297a4d61d5c40441b98372317a10ec05316dd08660298b68842f235c0954213a64e42c20efceef1b82113c77b41cd89d61c8494941c19f0632e41d58f7c837332840fc8c8e816f06e405b81c08393014c48d41c586e20dcc1b541b98372334a0e0cd7501723c720dccd25017e350a0cbc0110d7902de06280b71b05015e6728d41089e352a02acc1b052e2f82026c5471c8100967098cf68003085c00080251fea3c9c02681c5197a15f4012821700023fd47938f8d00aa0d941af821d0432361202ac025042e00047fa88251e4d013610b800112a2085c01280011f1a01346c28ff70a2e4012026cff5006b0874793402580024a3c01280011e4e3e3410e848c804b3a9c0128001006a3fb46a68217039232f490980b51b0900d610b81cb1f1206940008f8b1f1a16bc30d80570381009610b800112a200047538f8b1f1a16bc02a804d1f12186c01a802480af00d4016404d842e3e2c2438075005b08146a64025805a3532000cf8b188a310c10b80250c3200040268f270c4e3e240e382c4809b000401286191df23e2c6228c43042e070c02681b91f1901360e18619188a310c30d82c51f11000601286191df2014c7c582171d4e07ec0008f270c52189c30e826b1f0e3e247c6835f09563614800833728a1000601286191f16085c02681cb03923e2465e861b0c4a3e347c380011a9a02d46c28407111d013677c8f8b1d4e07ec026807480ab3a9c02b8216809b01341e98f8c809b3be47c58025042e186c1898f88804b085c02a8025009a070c0e28f27197a0d941af84ab1b0a157c2bd404d804a01547c58ef90b66085c75381fb03823c9c17c8ab109a2084c7c6819703be01341af91d903620cdc4d885a91579065e77c81a51f1607ec2d981cd032d0be610b8f8b1df216cc02a80251d4e07ec0e08f2707820ddc1b2835f0ade0be21bbc1cd0c7615c465e41c1834a07240cbc197197900960128ef9042e122479341b9858a3e240dc81c0865702d46a641b983fa00046a64025842e3e2c77c80250371070603a8c4518863d8c1628f8903820ddc65e42c58a8a08a629c92d8804b16cc7f7926b0b0e14b47c08f89197a3534012853703fa)))) (q (q (q (ReplayFast.packedGroup 6 0x19207bc0cf01ee005403884d501ca434c50e88af0eb20ff487b8245248a2cda067c091002a0d741ac815d019e2f244bd89790dae17c415687550eb616442f087910e8a2e2c0318731166a27449db901f01a6106430387530ad5033e00a835906ba03dc4be897f055a16445c680cf0267135403840f78122098a067c06301224dec3ac875b21ee1d1480489d10832033c94781e3047a34441cc8c9c819f20d432493b70e5217842ed88fb21bd01ee03d857f019e0d3c55c40cf819e08cc7d240cf802a0d3c559407b80f6033c00a809101ee2f1428284d1084610a40998ba9172608243ad40f78122135c07b82070a0a4dec21184290eb62e9c5c882098eee4ee494781e3047a000c10442078122094a07bc015069e2f0a067c07b04ae024406784d1092210b427987ff0e8e03dc8f380d0819f033c04880151792081c5048245166e0404170870300e1081e00a8bc904ae081c2e6807109aa03948698a1d043e06741aa875b0d7602f43194207812239b41968cfc819f02442e980cf085a39b467e83e51cc9033e26b8091002a033c1228263047e2cd2067c015069e50fc503407b868e02641ae807b0592081c12b8091019d0b2603d8015178a0a66048924684b3440c119c7f5207a47ac0384207918a095c00a815d06ba2f244be897f04663c641708b37276e0e2480f816901a61f0c20584b50c56081c92c424d8ed201c2119c015035e09641708b3680f701ec2e684d70dae455c9bd40cf9a5e406499a407b846600540ae835d049a235c00a835d05322f0c282842308522e9c5c893b91f963fb403d802727222a0406742998112098e8fd807084a71b649bb424d835e017426b823f8dae4dec34287548467174c1ae938e835f4edc0d7921e844f0cdc8b0928a84374ad459042118a7a4eda09cd28f099504b62b682988237092c65740ff9b4a398c73840cb80a62d62060c05316e1027602989e28093126c366401589b2032c24d850100920d648568fc71c4200bc1ae80150182027403184d909361404005835d02b213f471090ad023604e407f89ab025a27da07fc0ff025a26dc4d286d3064503fe50a824113aa17cc34e86dd064a495c07f411b80c60174080811b02730674038411b941e089403840c18196012426c849b0a020d648568fc71c4200bc1ae8015013a018c277904101820d4207fc09101fd030632e86a7053a01c416484d501ca03e48e6409d89b2126c280800b06ba056427e8e21215a3f1c1a480c10832046c07e8211013a2c6c5be90f316fd027604e813919460d32108ca9914da43cc2bf411b935204b44f740c193d62e4c5ca805d0662135c11d8fb480931364065849b0a02056c02480530182240418140c189b2126c27e839b1c423f1c0608063023603845ac8b0d04222d4a070c24b01c1046e8568b7100ba0404112822681c317dc71b40c18936468c32e8a1d168d012602484ef02ed012602480cb0182014c377824109b2126c27e84191f8e095c048811b16a20cac070411b9f8e136424d84fd0832298c377824102360404048825700a6388434e821b00c603441b58b530e7e17cc36e832524e5086e34e8053168a17cc36e83250e36064e42a903d21a62d1a08dc25700a62c2c03180dd09aa2c3a060c49b1c4242b47e38193044d0126065811b09ae014c26c849b09fa106471090ad1f8e012411380c104662d4458c832b092a018c10d42339f8e126c71084d909fa10648568049044e030402986d3168e2d4c18d8b0e8183014c3538b6516a62d1c366849500c615b4060422780a642b45af421b82021902024c05303260b4c0248b511632018c108c101044901260728053143a1974108874d0eaa1d6436390870f7a43dc2b687e100922c2a0c9c0e5091611140298b7316962d542718063070e0b4c02e81010d3a489208dc05309363f1c5b18053169e018c1698b1702020b92065c193019638842378fdf09b210c4281815907963f1c088d14d24b24542065c11b03260444360807101ca3f1c869875921ee032c5bd89f501fa445a065d0d30eaa325426a8fc7019649044f68a0d043626cc20f83e2825b024412b85d31a5e0f944034123847a037208dc193022201c408d86ef04822194084411b80e200bc7e38123023629fc096411b805e048c0388fc706ba0d6408d812d89aa45045be8ba9085608ca091c07101ca1b047e3822714fe45041208091025a1d543ac875b192a1ef43a28122844f01c43608fc706ba0d6408d80e5068e0264048812d0eaa1d643ad8c950f7a41943a290d50247048c2128263069a02744f74123a482283a08dc4d91f8e41ec21f8471044d04460c984d902221bbc180800b0482140c08480f101c6024466c83e517fe0e5a088c11b02223f1c5bd8063032601c4072819d13ea056453f8122833b03f41724111832601c408d8fc7019601c40728111024503fe12b80fe82473694758921d191a018c5cb8b9109fe1b5c1264111868e056404c90d30eaa1d7c64a884f248228340ce8a1281973f1c53f8159068e026486980910eaa1d6c64a8745248227b408880ca8237064c277811b060205da08dc11b032613647e38071024629fc281841909aa4504119cba904822df412b806301b9048e038834702b208cc031823f01ca04b41b5875901fa419486a89f68237064c0918071083e018c08d875921a5) (ReplayFast.packedGroup 6 0xac20ddc075056506de03a82aa835f01d418441a780ea0c0a0cec075060905f603a88cc82db01d449d4169802a42fa09ac0751889033612580cc8267096c09a411988f606ea07fc90302f9017e02f82a881ef01d498940df802a3dea06dc42b0791033e26e80870fde036a03ac01500ea017c18081c9019e124c067801500ea017c180805304d62db436e8329286a27742f1816503c603fc02383a3067d033e02f8301002a059406740db83d607a45ff83f50a1e00241c140cf802a01d402f830100a609ac0f180db16ba434c3aa8c9520c6033c4ee40db802a017c18080750aae014c135855316d901d60298074819f033c71c408b80ba49145b7407580be0c0414c826a80bf0054045807500be03da069c5fd1c6d017e03a801500be022c5e686dd0afe23fc3cb875d011f04cc9bd408b811601d402f82590191022e03a84d10afe1b7406d407580a601d402f801502d22db403a801500be05a4045834f1795022e03a805f002a05a426b8ab701a64dec17d87550eb248fc363879121ee29642cd8b8f092a33c408c8b3880eb01d40b480d30c320054140816b117222f4559869309ae1b4c194915f061a215442b865f0cca40f489c906f0fc643dc3c585f1026250bc0f386f70baa022c04780df102208243b6416b89ae1b4c06d415d80a6247a09cc053162101d6029816901a6186400a813900ea2d7400a80531232247426b84e3088a287433190d30eaa1d7c843884f1aee182c36a869b22bd01d61be807482730c1c0b48139026e005402f80710d561eb203ac015135e05ac53982fb0fc2040491f86c710ae01d42cd90f705ba2a4209cc16901a60054183813902ba0bec91f86c7041e166c4f4413982d6005417d923f0d8e04e42cd835d06b201cc0b683250fc23da47998cc110aa06f481e90d314a105b60398a3d07f2087a09cd039027105ae00a810f066a1a9c45d9447037e01c414e923f00e603941fc8c7c82d3014c02f816900ca4b045b241698922429c26793730fea41bc6bb85350fe6421c3c886d709be0a0410392c10652457c0f3920d02d61a6434d937c829f07a40c54139829e4aa2094d2af1052210440341198dae078ca1882fd061609b425c40ff894638ba069c01502da034c2bf8bc500be154c5e640d381a6017c00a816d09ae2f1c55b93cb00be00540b685ad156d034e00a816d01a6155c07f88550fb103fe0298015207a434c5ae40d38da605b400a80d31562135c06dc1a726f5034e11d822a8193014c5bc4067853215fa032c4cf22061fd481e823b0261017e02980c9060e019406980db022a017c08c8337053a084202fc30700ca034c06d80c900be0194351908b00e2005407f8a5700ce282202fc0650d46422c03880ff00be019c0b440ff822a01c407f858306162874072865d071e1b1c13690e1209103fe828808c81b7198435190af0672131c7128607005e160c0b7944f1de621cc0ab835d013211cc0d986351e75034e183806500e203242758129066e06bc9db91d301a60de425f886904220a6c14e80db0452150c07f8047002a0572094c233060e032409c8071002a04a459b8a57041a2822094c0710436005436b807b00e20054334821b0ba60944828806500e2086c8d186c7093a04a41bc853304ca0672094c56d00ca38945438129049a1bac86d419d802a3c5c74482dd036e06744e7421b802a098c539413984660c1c03286a30192005485783390dd604e411f835d0132086c122829d054a480c6ec838b074a0adc17b805d04a62cda122c3391c4a1a8c85784c7098612d48d186c7207212741bc873302ae150c20383ec81ff026407f423f867209941b1421b8672389435190af27f21bac26386110ab2404c36386cd054a11cc883815706ba1d4c0d9406781fa086c03382e482d34ad4520405f802a2754698805e81a705a490792b301a5087e1278cae841b0b7410f416da2061fd481e82ac8193005410686af060e019419b8e2522c21c9436886e90dd606bc1bc8a6b0192003c45f816d286a221a0d7c3370d5e1b1c366829d268d032610686af060e0cdc03287250dd61ba48b08e2506f229ac007816d0da201c400a81af0cba032411f9435111906be06d81cb083505b60b6824501a649640d78098855b47ac01342a38cf648b2129c5d325dd09361ac82150882000c1518e66842b0d641ab810c841b0054119820d00ca1a8c03882150afe2cdc19087ad141242bc19c8252842b085432e807109a6429442687dd0499085603891a3247e023436390390b16165c10a86d7002a0ab44e7943514e50ab636b84d3002a098c1568843279601ea156c6d70d09098e00a92b5135d083600a8233041a197450e8b5c841b08cc00a8b5d041a2da4351900716922c44080806305c9094e9fc8d86847f1b447eb40c980e2133424280c90afd08ce12c8306842b01c435190af220e0ce426390e306ba055c010800f06de476c80080ef042a193a106c0530d6a0194106801527122daa106c6b509a2123c27a87f5207a47ac01d4209a37e41fc170868b0419081e1b6844724c103de0298b6a819f4a3c0a7847f09c101eea1a8a0480cb01942bf8015069e09645594065853201ec00a80cf01ee081c5c58063002a2f245d88a1d033a08941fe810100c9081e00a8bc9012217c43aa8791192a1b5c9d98bb11746287492083fd0e62)) (q (ReplayFast.packedGroup 6 0x5bc0ba84510e0205cc47392c31bb20a0c41592b680d706bc033c35301310136026806b1386019c57c801502b203c44a48d9a80d70264048806b160a2bc44a484d50666094a035c05315b202640488761012a270c0358b0126421c4c038409580ce2be4360804c80d7001c0338af911ca014c56c80990d8219e44e1943f1605019e026806700d62c0ca1f809880d701944e187bf160a0b0415d406780ca270a026c05315b1009e1d8834a8043014c56b4017800e1c2402684db0936156a007c09900b60d741314007800e068400b80070a42144c2f382e2800f019c010800f002e001c0298027125a199c4944067800e003c00b85250a261a1c0ce8f8e80430574007c099002e09644bf800712f60e7c03885250a261a1c007802100ce01d407a88e3031a45e407590651b660e7442482050de5019e00b8259000e25ec1cf85250a261a1c7c7402f8ffa007694887f2802f00bc00b800f0a4200740498067045500be00b800f003a024c032817711c2026200bc0170dc600bc007837109ba01ac0a892591fbd01ae01784e902ba0194551406783da00bc1b983710151016e0948098802f13740894007800e005c0ae90ad00b5005e032805b00d6001c033890d0852018c277800f002e01b401781630866321a033c09505ae019a04ac007012a014c497409580b600bc1b8929480cf019c02d802f06de0dc417a92951319019e029806680d700bc1b782f080cf019c003806510f1019e02d800700ce096c496406789220c7c82192e910b61c5c2f4840f0142106404a88b308a9016e003805b00a621f202dc017001e016c035800700a6249c44a806100cd016e003802f09d2003c2248371002e045402d806d093a16840db8419086a0574397849109e61fdc87b811d01f2040424086a700a623b208ac00700a6249c121806780ce05743978065036221e2033c007005e0dbc007802126c603bc486842b086231e2003c115000e08ac41d800f0042144c0778067031a062403a812b024e1d5c0a581d106bd04ae28980070a4200bc2f385d700ce144c290801d03da003c049818d00ea0454003822b1076026412883291a7e052c72c4067800e148400e81ed0a26019c2f3812a80cf003c08a800700ce08ac0178017287610bc0368001031701d411f412b801e00740498099031606ca003c00f003a024c01783730a420dc40f6800701531e340548223082d001e290801d03da003c04980990a2604ac00381b304be06240c5c26b06ba062a003c0070c8a18e420740078a4200740f6800f0a36144c104818d033e16740038ac914f9067e017800f0a36005c035819f1926071421b82bc838b180415e412b8a4200740f6800f0126026428d8513002e0cd40d1812b04460714300814b00da4c040c482a90c72224a154c1b306ae09aa111c6370c7e06ca095c02f0866103a08ac5250a52144c0958223022a0ce4712412b805e1124010801d05525034371812b07890aa600e81e90d46003c04985210a26179c0d982ad0e4a42bc1ad82a8855b007400780930a42144c2f3836f0ac50aa604c80170042007400792e10006148428981150bce39b20d9c099001e144c12081b300ea0632135c521003a07b410842418c2e02620a8c02f06de0dcc0a8422787ca40aa108c72b0133014c13582c904b2014c1358099048222fc15680750002084419b93b7044e0d7c96283f684230ab403a805304d6026412080010552414403a86c7006e074c06c83d704210ab6120809900a609ac351801314c21d848578a73020e26ba120c0150559026612082b100a615fc04c868910ce39c2120c2b30562014c13586ef04822acc53082c9238a0adc53942c985660ac41a842b78f0a0aa2159c05304b209aa158c075055b014c04c8e5a827b3ee409e42aba81a0d42154c07106390a760298922842b014c46c420b841e082c10a8003021a385c72e825f053908561058bff02a6097c254420b86ae082c10a40fb81f63662152c23706b6504a14ec17925950a6e11e834a8533020c7fd429182a6043403f922e84c7386c736820519f9094e8f8813a84a309644c04077a7d202a403b41e5954a2bec0f28bb082ab0554366424f98aa313c2278bf2836f0dc41b783b480d301a41de40d9837603640db424da0b6445a122c2bb06a108fe12c8350847701941a842339996330c2278c7c845702a441d41d98aea28cc580857715c906c624880fd21f247220d4c3ed20320fba098ce0f050a3842093c6810eae06ec2ec81d104c9035607287630eca40f487b80d4806f00e401b81ba81f70a446c840678a361484307840e80cb4954098925501f6019419c8751281a019c03891030fee43dc41b92c10e1e4914583406781f61d84032d25509a203ec24880650532296c3c38a6880cb495407d806500ce440c3fa903d09a2049c88187f3210e06a42cc8a64824f4dec5344067821e0cd43538127059a01c400588370362197495287090d8e4104026849d219d001e91f859d04be07642a7818d07ce001c0d1930080cb0194033413181f6440c3fa903d09a204c402993aa81f701d412c84ef01f508a674c8f62842f01f410b421f807e1282099c133210503fe10180fe843701d47bc421180ea21d2107c075071905de03a8176841b01d43bd420980ea0d7a103c0750c19079e03a827c837f005421341bd80ea) (ReplayFast.packedGroup 6 0x11605a8044805700ac02e405180a221446624009835e03d474a800900ea261c01082a70e020a7c0f480ea81eb04bc2e6810d00ea261c01082a70a9e0a7c07a413180ca2da2097ce950012218c0868075130e0a9c0108131040604ba098d2c3004104be69b828519d904b668f81f71aa9044e5ee8985186501464288050821b043438081ae821b3a5400481e900ea261c47440a78ab2029a084c0651621031e00a8164809f013c1bb806c809f012c02740bf89d6170c54340bd88a2008205cc0bf0172317205ac0bd0169011666a80c7008903a60b884c8812b0cb404c402180ea00540748095004104161bd84c30461040e07287691fa61a52074d2c701d103ee00f859481d3019404a807500a626ea05ac85119aa02d469440bb80a6291a014c02922b23c9a04bc54b2005022e029806516d5017629883a70aaa4efa026cd3719da0a346ab4005800a0964073400580a603ec02689df0f7e0012026c05300ca001603d80e7020e001407d80c10da6135426c84e301ca013405d874c809b122c0728445083210c421d8b5516960e1c084805d00c603948a083190e9a08945b7865d0eb2126c09683ae800b039c083807b09b203ec2718097043a022c0818b4b000a10c40978b54800b03ec34984d503aa01343db82b501ca0a7400280e913bd040e07d84e3012e022c10e869309aa075402687b701ca136414e911d0876056c074c10f153a22d42b081030ebe03a2081c6dd09aa138c42e87df068248340eb815e81d34dec04c4097a62e10ec0868b4a811701740808445043a022c14b87490e7a05fc0a0883d06ea0e148df856d07422d2c24c843b0769001609b869309aa2494490844509c60c4436e91cb249e4a44411932f020a040c3aa809710aa03a489c87c90e6a00143bf87370a1216dc13982fe821b126c0868e2116a9043603180e50916111420f83870212017435386c90cba1da43ed85ab216e46ba084c4e30d3a04048779116820f014c5af40fb80a62dca073c07b0262039c0268099012200546a68fc7073232f407d8063172503ee04c80150122353446b8ef303ca00ec9c882e681cf026403d86d701ce03eca1a8a1081f7026404884d703e24dec0cc87550cba421c3f0805d210a0d3c50640e780f6026400a80e706160a6a073c07b0132056400a84a328b501ee073807b178e02640b58bc480f703ec02e807b01ce2f1436b809909ae487c136937b265a1d5203dc0e7178a1b5c03d809881f7155c04c80e7035e0c8414d40e78aae039c18582bb06522f1a073c55701ce01d41a5823d0131039e0738557009a03ec5e38761067201740838a0481f7039c02686dd055e155c04c833500f5039e122855681c7306c61081f31815015e0078057054e153c96b82de80af015c2a58189001204947f78043001e038c038406180c2293a071c09903c6077a02bc00f0e1100f633f8dcf00ae07d46e0844f1ddd003e03a800b001e00f4071800f01ce002c03a8099029e03ec5fb8bf51c1e04240a981b5112504260058bf517ee026408482170226081c6c88d670e021bf49a5810c829f026413c827711ae224a07dc00f00160264084814f1c760a2c1448e431b2a1c0407d414f8132042400780e7001607fca04800b013203ec37f87050226224c5ed8bd90b7d044e00580fb0dfe026410b816d20322ff41f540fb85220262071c0750ec2062a01ec099251a195c2838368801f03ec071803d01320424007845081f7053c329851f01c600f40058099021201d407d845703da044a0a7c0e3007a002c04c810900ea09f49a6801901f61c040a740e3807a01d40c381852746038a094c07501e100f603a86570016026408488d7033600f407d8c710251066e13280750cae110c073800b0132178c10585e311ae11942318357001602640cd83be81cf01d412c82aa81c702640848075234e23e4946939b1342038c03881fd01ce13c2053c5c502b9001e00380a68427001c109420f800e0b42104c007249101e60038078840b001c12441fb800e43d208cc007023107e60038e3083cb001ca2041c9800e4baa0e2c00714d506de00386788367001c94341b1800e3d3a0d0c0070b19067e0039264833b001c1774177800e2a2a0bac007216105c600390e282c7001c32a415f800e3ec20aec0070a55008e0038022801f1c0400741518efa0262098c28106a104ae30a821081f703ec095828f0bbd04ae72982951c2104a60948e4b026104a66cb8d990506364207dc0fb1b45049e03a801503c90476613918717d9045660d8c2d03ea2fa2089c35d0142026207fc1c325b503e600390130bce148c2dc8078805b3a9c0168f8a81eb03d407c828501fe36ea07cc9d31a2503d647581f703fa0a1469040eb91d203d414280ea81c7038c07c8f49051a3dc207cc0e305260a147ab40f59e1a34d40fa8ede81db002c0d740eb91d63712071ce031bbe0a1c6f54095841e0262033c0470131007e033805311b20254277816f003e00340ba849101da038c03284d110ee057c6cb8d910506299a050ce391c3607e467e409581420252054c6af02e205d419d810f059d0286033821502de05d4006801f01da0054a03409580ce0722035c8d10131019e033806b013204240b9816f02ea11443808095046e0d5c17680a11d2e3b8c0fd8f58814305cc0b78344812b01ac03380990212))) (q (q (ReplayFast.packedGroup 6 0x1c941ad80b5020901e67e38723035a158a011ce7900de0054011821080df179c80186eb0e45008e7e384d91cf2026400a802306b6140c1f2854c80471c9439486e902e207242b282650732076a00dc01b00de008c0d9835b2231008e011826700df13640374045808a13e40ca406f816e0054037808f016e0054037806b006a01fc54386eb03d901be24d86a30d9a43142a780a71fc2126c27e80b7012a006c011801509d607e4037858b00f205c405f824107b203a426440bf895a10140e6406f80de340c862406fa18a006c2a7867b002a126c04a80b71fc2029c05f815d03f21564037815a817f07e405f80e9828a056a053c0b7218a005422582d528521504053802b0131031e00a8414816f175c05b849b09b23f843518f1f012a006c27586cd0366031c0b8855d0292056a063c49b0d461b340118a87207624f205bc49b218a006c16a84a7129d025600d80230d46126c0db80951e3e03e204ac0990036126c33086c1218a1a8c00a84eb02a2090401580d50a9e087c10b80810d9a162c26c80e8811f02dc2e285b900d501be2758149016e15742a280788037007c48080230936005400d405980a624aa00dc01f0a4605cc0b7801b0a3a14548d180f9011e48bc10840238046126c048817680470054179802e800702540388023025e000c0e7806f1501000e00180c7025e24c42974003825e02640858c5300b2000a097c023035a042c25e84b107e9042e6218021021605f461a8bf30526315204acc43012a04bc0be8023035a093a097c0950216310a04ac12f126200fc01181ad012a257c74a8132812b02540994059807e05bc7fa807f03de476c287915900b1025600a809506ba0592099c023035a06ac99f852e825f12c401181ad097a0fd2011c0230257310c03a9114823b091c1258b70822b2f844b38c208227044c08e811517ae0a4c5f3411d82262fc41498c50822b1734101811317da0a4c61540f38a8a49fa011c16f089a11d4235812f087602640998115007e473c4c3865724fe15141dd83951e96008c079807f183604740388165025504764af81f7023904560998099025e10f40b784bd089611d4258846b07ea22a4946803907764d740d085dd022904ce03a8c42822b3ff408a412f88ea11ac1db81d3076904ae0d38c02824b310c010817d02da2862091c21707d504460889391233606ec1dc81d882230a04458882d114500960128098821b404c2dc893f079649ba082ce590131016623c8475089a0162081c02d17fe153207ecd71013103ee04393f9120903d60198439015d00be0178099004249ea017c7ef01ea00bc5ff809904be141c010802c81eb0264010914281bb151c91c402f80a6003456b80dd00a6003456b84910042007c07e802f15be4a643b38c950f9e1fcc9b987e715ba04cc569402fa4e2014c0068ad7005e03ec56e84cf100a471c5688423020a2b4a017c053005e003456b402f80a62b6c01780dd80ca26ea017c05301ba00bc56f40dd80a600849d783c315b902fe37580be81a70a040c840b783d601aa053c173014d0246106801e811b023400f408f80ea084a02ec66d013100d64508098801b29fc01a800d002a01741ff403589b210fc006808f01223f1c01a8639016e02641e683cf002a07ac06982db0255034e1e78a810a9902de31c83f307da01042d1838281233f7c237907a811f10fc0068fc7002a02dc1cc81668057306c61081f7187d003604c808f01a6136421f8015001a4964015932901223f1c92c915104ba0f3406e80eb80a60ba206ec1ed037102467f78e9107e100ae047800d24b2050c26c843f09ce037427e8fc708d648ec8a882990986005426c843f09fa11ac0d2861909ce024410881b90c8618e41ed802a81233f1c0d2843f0c3200540e881ad07e218e465e802b802a02446a18d491a8a00ac6a040dd811e0034069801524b202444128d24801b023c0a1814b001a21aa06ac241150201aa006c08f014a10fc1e5860501a6136485681bf002a035400680dd150248bc02081a9040a112c8ad86590ca206f40f18ef71dda0c3c5e740dd8796136421f8015234a0fbc092837f035a285c31c827081ab0f2c26c843f24b23f1c8a840d382b229fa047c4d9087e023c1e58fc720f611bc0888fde8173014c5a6404f87961364027408f837e02e497380af011e00d426c843f037e2eb45108d8b083e2e62047c053037e02e497380af215a10fc069808f08ce116c349929916ea01c406a8d8a81a702e426c81bf13ee0264510823d01a627ba047c1bf25221d5406e80cb011e026206ec3330bfa04f438c40b9a15a10fc00a8fc7013202e408f803b09a603744f680e506a9037608f80af00c60b644fa809101fa0daa05cc099215a03ac01d403580a6026405c84d9144212cc856843f002a00d45a68b5700c6107c0488d43073232e201ac4d9144212cc856843f002a01c436080af023e13540728355006a360a05cc4d9144212cc85681bf00761354072809901721b0406e80eb8cce040a06ec091047a03ac06e89f7064e094a075c8af13dd0376031841f01b902e604c8091215a00ec26a84d9144212cc0df91fb169e2d64031841f0245016602c8022816b3e8c540405d89b210fc04381a900ba01fc8ba405d810e136421f83f3024a41ec24c825c80a303947044045808a331402880b918cd) (ReplayFast.packedGroup 6 0x1f426c8501009a11cc0128012801f00ac007835b100500ce037818300560d6c0e1825f03a200440b78a5d0d1e03a421880e2801f0044000800f013200a63f7810280230044000400f813203fc043802909de139c07d805f09f2056402280e7075a003c0e38061010600ca022c0ff0c9a016c0e9804480cf132437d836680570004273806f00ce060c0c0800303a2073c12f81c30056023c00080f702b20414057907109b210c41e59150812f05bc04b86130faa0b0c0af408f80ce000c00080f702b20044273816f24b2235c10b84d9009a004c0ce80ef011e0f9411380d501c5023e00080711f8e004400282750c260394047401380021364008800509ce0d9c00980c50a1609c497388c11b1d002600481c080c30024030410b8012108200bc009002d02ce00480b2820b00241104103801219b207fc009048100d6004803481fb002438640f9801230f207bc00906c103d60048d4c81e700246c2406780120d7a02fc00906c900a600481148027019c04c4001801203b404c800108d22ffc009400181da03cc01480090132005401f92590002361477c81cf08ca017c1c04029801203cc47c823725be060c01440f3801203b4081809881db1fbc03a40e9801213740ce80e90cfa1c2a074c009033a057c4c740e38c2620ca06ec0651691035e00480990bc6153206ac3cb27ad0156004805480eb01d404c40d3801235c205fc0091ef502f60048f92816f00247c64079801201e205ac0091e4d02c60048ec4814f002475340a19f8e09c42eb88c70161025600493ae8123059402340858012310a03dc0091f0d01d6004927a80d7004400680050012003404c825704ca3c9a033c009278d0176004846880b7021c041921301e9011e0048e5a805b00242a64021801232f200fc00900590056004885e8017004c004c00901da069a004c0090016008403a81af0132011c050870126a2395473882931b49002e03a88d70e72019c03a80150132235c39c835d0016007c4c391cf012a017402d401f804201d400f8a1901ba1b12033c0990012008403a8047239e3eba00ac00900ea00540b2812900ce02648e7804680cf3ebc010405b80123c1c7d081f71e89007e004853b0402002429d882b12ed0066032807a8013002404c400f81223e747cd861d1e7900263f78009010e4a3c8ed81a7003207ac0f48bff27f2021400f825f001d007e1ae820724ba0fcc23687ab04de145c28780750766466403386cc8033007c0f581e90a3e00640f3401f80ea23e405e4009834e1fbc00f8bff0012016a00fcbff014e01d400f8021010e06bc00784af00d61b1c07885970b16044c0d840a7835e01d40f593f9233242d204ac07501e61b1a048c6211e82186c3138f42811f3814703861b1c0101fe151815c80f31fbc6b8407789b2140a037c011047d004e0098f2680d712dc0bd406788f611dc03a801f02aa07ec0ce83d480c3018422c814c80c31174229405f89064b6a026c0030169003e00781ae8087014c5b040139052013411b820303ea3e2c782802100123e8402f8043108e004a02fc2031f1601d411b80091f4200840fa8f05031a14449fd8f59050e3dca026c829046e04b46a68075004200246ab804d031a14449fd8d37050e34f2026c0210086211c026405d84b2049a02bc165008d012602982ea807b1a9ca2a84b126ad009e3538048804b00fc5409259282d008e0328a4680273d641468e048023006c00a801108e21aa435686af0026089c3f7802301fa151c0b7827b054e057c02f868c8047004c04c801108e23884356800d127a1fbc26c850120560f8411386af0d5211dc360801509d602340b480710046152c1b3820906b600f475980d680470264418821b01a6009a009c023002211c435786ad08fa11dc23f86c10036005427580131de6119410b800d09b23f1c81581a307323ecc1ec87d102c60d7c2a781db04c9004e00d80110d52008c06380150025008e01180110d5e1aa423886c1002a086c069815107620092015c4d901f5009600a8f7b06b641f2011c01108e213642808477002a13ac07d802306b61c7c1208fa301a9008e00886c108e23884057800d0d5a006c00a835f027e08a408f8d8480274d0434381eb0a9e0842008c0110a1e07ac00d8023004a1c94009802b0a9e15142a88183002a3f1c2b18399197a08a4030402b813200542a64025802200941ad80230a1e07ac033402580460054008850f03d6144404c801b09d60d7c035824100560cdc2a78a8111ae09fc0b4807709b2004c7d140238fde00442a38fc7001a14fc2a585490132006c00a802300ba3a8423288d707ca0e4c08840238022152c26c85e50d82006c01184eb11ae0f7409282172722132407b80128047136400680110bca152c287850d00460d6c394861108620432011c01500490046048800d004644cc18582a50046136c00d8015266e3f1c45590fb01321fbc8e286e30d8213ac0088057150219b202bcccd01c6048a008c0990022065c8ec81dd00ae038c7b0805c8047026400a84eb00de008c1af833700f24a3c39082410056035426c8fa280f3006c00a872309c21ba4009824101aa235c13f80779d66017a011c06f09b2008c03b872900f20d6c07f92f3041e140203bce790d82005403f86e90e4205c42b28077044101fe011800309b239e4037801509d6)) (q (ReplayFast.packedGroup 6 0xac006800b000a00047e3803304aa036c021856d004d002e00d80430022001c006806a8013154c04c4001813200ac0008009001a012400240018002003c0008057017d0006015801d000e002c7e38033003210ac125805302024074070804300021d24843832f0046135400f4001a22e005c000401f80c6014c011802d01ca0c4c025874f06ea136421883cb0e8a46ac1f7401d80560074005805b0642037a00ec02b0016186400d80430ff600c2005c00b0023002404c400b800e0044021805300160074019806f00c217d401a401d80a63f1c04a40118016014c04a801b006a0ca402980070016025400d80350bea1b4c38b88590f9e1d1441080110bae0092008c4d9049638dc066843b0065002e00e80570016001c029813b0ed6217480880350036004200ec0070086015c005805302761d8c2c090d5004100468cf808c8013002400e84dd003e004200ec01d203201d2008c0090021007e07e86e703de017200ec029001301cc004804d09ba035c9fc87ef01f900260e78008800f014c0368093000e007c01f87bf00f5001e027800d003a126c273806d00b2136421d807700ce01ec02293b91f96231c0a181470232011c226800706fe3fcc4cb8844808b013c21d84d9001a021400e849b00da024c03e85f3084a092c04f8613008a393c6c485a100d2206c056859305f218ba033c137009e10ec0338076809f013c0368093001a2294042404f801a0214125806d012617d4019842b009e01f439f881b0c5e173403c806301a101e6044818e809f00cc006808500da024c20e809f1c9e1cfc090401d80a6007400f806d009e0034002404f80a6007400f804300f2013c03e407984aa020200ec06d0126010c03284d100f60074940406d80a601b401f807b258e007a036cfc7010601ec019800d13160212025c495049a46ea01cc04b00723f1c03640478902462415f4015882608e41e8817501b1002e0298014801302440058047001201e40264047812201cc0e580470099002e005804d0121002e0058091847a02d203cc43d021600ca023c0b10c7a02dc11780f3008e22dc11680be80130ee40044049803601e40489141010900b6029802c8013002401940018002012202cc00100b1025e00080ea812b0004084409380020322048c001020d023e00089e4811b000409c40858002030203ec001019501ee000809c80f3000410e405780020b1a020c001263500d60008b18805f00045aa402d80022d6a012c0011619008e0008b6480430004587401f80022daa00ac0011395002e0058015008201f40494015803e002c25d84c1096e005200fc3e90bb618e40f5801f1fde070c05e401f83d6034a005c00b005a01e400583e1004600b40d6859f003e070c012401f8c964a3c081400b803e4454005802d07be04ac09a801581f60052005c02d003e1544005915901ea0084061807a803f00b400f4023800200b47f7802307c2098401a402380ae3fbc0168023005e04d400f808507b500be0178179014d015e7f7802d01a600b43f7856a805b0fa4006802d062e000402b402d87d201047ee802c811705d41d7407380020982021c053008501c6357810f2311013e7e380330856013a021c001011601c409889e100e602342168429043a00cc9d98b77249a32543f98fa900850236000808b02622784038808d000201cc045813102c210bc73240738002022c09889e1013605840388073015e108c0518d650bee087421e8001011604c44f08071011b20fc019408b800200341e040839f8e0062027c4310066013c9f040819f8e00ca039c00100a62d5a038c0010431019e000815a80330004015801b0032014c0378b7500ce2dc40198071021e407458b407180de0004015801b0032014c5ba803300ce2dc42b980630856407458b833b0d5e0e6c6628073023a0f1a037c0010056006c033803100de087426b890f109a4f2c04c406f803601ae8a0803080cf003401540198002025403380190496026406782672669019e07680c680c3018c2158573049618c440f82b90075017e2158f988067014c019405b80020cfa00bc681011a005a001c475097a30146238003185100ce000806116a200cc02d8b0a806700045a380e500be00cc5a781e100cd017e000803300be27640338061121608ec340801680cf000405c800100c22d44349945f01310186000805f13b200cc00d80b900c22d3c8c68169161619741708101236a2d1a030c0010066006c05c9141168d017e00093a5168d016e00081930fc100ce0008033274e0b12026c00104cd008e0298001009a008c4ca92c7017501360068fc70002014c0268a4500be016a026c00100a6290c000805301c2013202dc00100a6016c03982e90ac209a41258cac80bf0004039805305d210e42b082690235016e0008a43085601360068a48808b0004134824b0c263ce201fc001011500ce00080dc8057000404840258c721fbc05e401380020d0a008c1030fde002a007c0010679000e45b8410800303b40008099005a2ffc0768099003e0006001806b0001000e0008003001e00fc00884ef09ce01bc0c192591502020403e84d91f8e0034759807107320e0c073801307ca089c04b846b00ce08d47b581170465004e04c800f00060c5c02e4003800201bc0c1803300560d6c00784e704be000c01f92591502) (q (ReplayFast.packedGroup 3 0x7e0158503000e029400f8087080618542044015800a00cc215810f0d4e0b2c27681570616000c05593d50826005426183d10546022c0ba81c5006e025c662401f80560034008801b000a000400e803308561a9c24d810f09da052c059840d01f2120200ec10f00790046000802b003a02a400c801109323f2c03891db007224e402a8098803b00ac021800d000a3f1c218800d0066028402f4011821e1abc054801909320e44838936300e2287c2a1844b033e453a003c02b003a006400680050022001c36b85bd0131007626284b705423a9200bc02b00020194029835100364634021803b008203c43448050801f) (ReplayFast.packedGroup 2 0x56002c000801300a6023c05f4001800200ac0078053001a00bc0018019001200b2001cfc700550006015800309b20002001c43100550006015800d0022006c0028001002e0074019842b0496043c35382cb0936001c276801f02ae00541858975000602ac01093d50825008626183d100fd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30861 : (runProg 6 (evenMask 217) (s30861,get4 s30861 0) p30861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6237 := (m.poolC false [15, 18] [40] 0 0 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6347 := (m.poolC false [17, 63] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h16 h23 h29 h30 h64 h72 h76 h78 h86 h87 h92 h93 h102 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,(R Z5301 u106 106),Z1108,Z1108⟩,⟨Z2021,(R (R Z6255 u16 16) u92 92),Z2021,Z2021⟩,⟨Z2816,(R (R Z7286 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z227 65),(R Z4230 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,(R (R Z5467 u86 86) u106 106),Z1307,Z1307⟩,⟨(R u107 Z2241 107),(R Z6767 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2985,Z7423,Z2985,Z2985⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4499,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1558,Z5647,Z1558,Z1558⟩,⟨(R Z2484 u128 128),Z6934,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3202,(R (R Z7617 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z923,Z4708,Z923,Z923⟩,⟨(R u102 Z1776 102),(R Z5802 u106 106),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨Z2653,(R Z7137 u30 30),Z2653,Z2653⟩,⟨Z3561,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1160 23),(R Z5322 u86 86),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2057,(R Z6458 u30 30),Z2057,Z2057⟩,⟨Z2847,(R Z7312 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u23 Z316 23),(R Z4322 u86 86),(R u23 Z316 23),(R u23 Z316 23)⟩,⟨Z1343,(R Z5491 u86 86),Z1343,Z1343⟩,⟨(R u45 Z2297 45),(R Z6809 u30 30),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u107 Z3028 107),(R Z7456 u30 30),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u12 Z589 12),Z4573,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u29 (R u23 Z1583 23) 29),Z5678,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u113 Z2516 113),Z6971,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3252,(R Z7656 u30 30),Z3252,Z3252⟩⟩,⟨⟨Z986,Z5207,Z986,Z986⟩,⟨Z1840,(R Z5842 u106 106),Z1840,Z1840⟩,⟨Z2674,(R Z7185 u16 16),Z2674,Z2674⟩,⟨Z3616,(R (R Z7851 u64 64) u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1206 23),Z5361,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2092,(R Z6594 u30 30),Z2092,Z2092⟩,⟨Z2878,(R Z7340 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u8 Z365 8),(R Z4354 u86 86),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1384,(R Z5507 u86 86),Z1384,Z1384⟩,⟨(R u109 Z2324 109),(R (R Z6862 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3076,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z751,Z4616,Z751,Z751⟩,⟨(R Z1621 u93 93),Z5705,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2550 113),(R Z7002 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3393,(R (R Z7684 u64 64) u128 128),Z3393,Z3393⟩⟩,⟨⟨Z1009,(R Z5241 u106 106),Z1009,Z1009⟩,⟨Z1890,(R Z5862 u106 106),Z1890,Z1890⟩,⟨(R u113 Z2718 113),(R Z7218 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z3950 u106 106),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R Z5438 u86 86),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u43 Z2217 43),(R Z6732 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2949,(R Z7380 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4450,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u12 Z1423 12),(R Z5619 u106 106),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6906,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7586,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z4681 u106 106),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5776 u106 106),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2612 113),(R Z7055 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3460,(R (R Z7739 u30 30) u92 92),Z3460,Z3460⟩⟩,⟨⟨Z1042,Z5274,Z1042,Z1042⟩,⟨(R u102 Z1981 102),(R Z6066 u30 30),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u102 Z2772 102),Z7246,(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1119 u30 30),Z5305,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2035,(R (R (R Z6291 u16 16) u64 64) u128 128),Z2035,Z2035⟩,⟨Z2827,(R (R Z7292 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z247,Z4240,Z247,Z247⟩,⟨Z1315,(R Z5471 u86 86),Z1315,Z1315⟩,⟨(R u43 Z2245 43),(R Z6775 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2995 u106 106),Z7430,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u107 Z551 107),Z4512,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),Z5651,(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u49 Z2499 49),Z6938,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3206 u128 128),(R Z7633 u92 92),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z932 u86 86),Z4724,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u43 Z1792 43),(R Z5806 u106 106),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2662,Z7160,Z2662,Z2662⟩,⟨Z3574,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3843,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1164 23),Z5340,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u8 Z2067 8),Z6470,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2856,(R Z7321 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4333 u86 86),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R Z1354 u92 92),(R (R Z5495 u86 86) u106 106),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2307 45),(R Z6820 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3037 107),Z7464,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4580,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u29 (R u23 Z1587 23) 29),(R Z5693 u106 106),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u113 Z2520 113),Z6976,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3262 u128 128),Z7660,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z991,(R Z5213 u86 86),Z991,Z991⟩,⟨Z1850,Z5848,Z1850,Z1850⟩,⟨Z2679,Z7190,Z2679,Z2679⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1210 23),Z5378,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6616,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2890 u128 128),(R (R Z7344 u16 16) u30 30),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4361 u86 86),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R Z1409 u92 92),Z5594,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2328 109),(R (R Z6882 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7561,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z756,(R Z4652 u106 106),Z756,Z756⟩,⟨Z1630,Z5756,Z1630,Z1630⟩,⟨(R u113 Z2554 113),(R Z7006 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3432,(R Z7693 u92 92),Z3432,Z3432⟩⟩,⟨⟨Z1021,Z5246,Z1021,Z1021⟩,⟨(R Z1913 u38 38),Z5866,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R u113 Z2726 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3670⟩⟩,⟨⟨⟨Z177,(R Z4193 u86 86),Z177,Z177⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5442 u86 86),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u43 Z2225 43),Z6737,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2959,(R Z7389 u16 16),Z2959,Z2959⟩⟩,⟨⟨(R u14 Z477 14),Z4462,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u12 Z1427 12),Z5624,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6913,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3143 109),(R Z7595 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4685 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5780,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2617 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3465,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),Z5280,(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨(R u102 Z1988 102),(R (R Z6098 u64 64) u128 128),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2787,(R Z7251 u92 92),Z2787,Z2787⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1151 23),Z5309,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2044,(R (R Z6345 u64 64) u128 128),Z2044,Z2044⟩,⟨(R Z2836 u87 87),(R (R Z7297 u16 16) u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z4262,(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨Z1322,(R Z5476 u86 86),Z1322,Z1322⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z6792 u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2999,Z7436,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z558 107),(R Z4565 u106 106),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1575 29),Z5667,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2508 113),Z6959,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3211,(R (R Z7643 u30 30) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u23 Z941 23),Z5195,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u107 Z1815 107),Z5811,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2666,(R Z7173 u16 16),Z2666,Z2666⟩,⟨Z3589,Z7813,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1168 23),Z5348,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u102 Z2077 102),(R (R Z6534 u30 30) u92 92),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R Z2865 u64 64),(R Z7325 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4345 u86 86) u106 106),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1358,(R Z5499 u86 86),Z1358,Z1358⟩,⟨(R u109 Z2314 109),Z6831,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3045 107),Z7490,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z4596,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨Z1591,(R Z5697 u106 106),Z1591,Z1591⟩,⟨(R u49 Z2525 49),(R Z6983 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3322,Z7665,Z3322,Z3322⟩⟩,⟨⟨Z1000,(R Z5218 u86 86),Z1000,Z1000⟩,⟨Z1863,(R Z5854 u106 106),Z1863,Z1863⟩,⟨(R u49 Z2687 49),Z7196,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1214,(R Z5403 u106 106),Z1214,Z1214⟩,⟨Z2177,Z6694,Z2177,Z2177⟩,⟨(R u113 Z2924 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4365 u86 86),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1414,Z5608,Z1414,Z1414⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6889,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3105,Z7570,Z3105,Z3105⟩⟩,⟨⟨Z773,Z4672,Z773,Z773⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5760,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2558 113),Z7014,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3437,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3437,Z3437⟩⟩,⟨⟨Z1028,Z5254,Z1028,Z1028⟩,⟨(R u109 Z1930 109),(R Z5989 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2745,Z7230,Z2745,Z2745⟩,Z3686⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4202,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1267 29),(R (R Z5448 u86 86) u106 106),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u107 Z2229 107),Z6742,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2965,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4488,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u12 Z1432 12),(R Z5639 u106 106),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R Z2456 u64 64),(R Z6919 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3179 u64 64),(R Z7599 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4689 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5784,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2639,(R Z7097 u92 92),Z2639,Z2639⟩,⟨Z3496,(R Z7764 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R Z5292 u106 106),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u102 Z1992 102),Z6218,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u23 Z2794 23),(R Z7259 u30 30),(R u23 Z2794 23),(R u23 Z2794 23)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1155 23),(R Z5315 u86 86),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2049,(R Z6412 u92 92),Z2049,Z2049⟩,⟨Z2840,(R Z7305 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u23 (R u8 Z306 8) 23),(R Z4290 u106 106),(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨Z1338,(R Z5480 u86 86),Z1338,Z1338⟩,⟨(R u107 Z2273 107),Z6800,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3011 43),(R (R Z7444 u30 30) u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u12 Z581 12),Z4569,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1579,Z5671,Z1579,Z1579⟩,⟨(R u113 Z2512 113),Z6963,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3236 u64 64),(R (R (R Z7651 u64 64) u92 92) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z971,(R Z5202 u106 106),Z971,Z971⟩,⟨(R u107 Z1828 107),Z5816,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2670,(R (R Z7178 u16 16) u92 92),Z2670,Z2670⟩,⟨Z3596,(R (R Z7836 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1202 23),Z5356,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2083,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2083,Z2083⟩,⟨Z2870,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u8 Z357 8),(R Z4349 u86 86),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1362,(R Z5503 u86 86),Z1362,Z1362⟩,⟨(R u109 Z2320 109),(R Z6850 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3061,(R Z7502 u92 92),Z3061,Z3061⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4600 u106 106),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1608,Z5701,Z1608,Z1608⟩,⟨(R u49 Z2529 49),(R Z6993 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3328,Z7675,Z3328,Z3328⟩⟩,⟨⟨Z1004,Z5235,Z1004,Z1004⟩,⟨Z1886,(R Z5858 u106 106),Z1886,Z1886⟩,⟨(R u113 Z2708 113),Z7207,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3652⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,⟨(R u8 Z1218 8),Z5411,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2212 43),Z6714,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2937 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4430,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1419 12),Z5613,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6901 u16 16),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u45 Z3117 45),(R Z7578 u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z813,(R Z4676 u106 106),Z813,Z813⟩,⟨Z1654,Z5772,Z1654,Z1654⟩,⟨(R u113 Z2602 113),Z7045,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3454,(R (R Z7729 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨(R Z1037 u92 92),Z5268,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u102 Z1973 102),(R Z6038 u16 16),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2762,(R Z7238 u92 92),Z2762,Z2762⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4216,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1302 u93 93),(R Z5452 u86 86),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2234 107),Z6758,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2973,(R Z7414 u30 30),Z2973,Z2973⟩⟩,⟨⟨Z512,(R Z4492 u106 106),Z512,Z512⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5643,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨Z2476,(R Z6924 u16 16),Z2476,Z2476⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7604 u30 30) u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z894,Z4698,Z894,Z894⟩,⟨Z1755,Z5788,Z1755,Z1755⟩,⟨Z2648,Z7114,Z2648,Z2648⟩,⟨Z3536,(R Z7772 u30 30),Z3536,Z3536⟩⟩,⟨⟨Z1101,Z5297,Z1101,Z1101⟩,⟨Z2008,(R Z6237 u16 16),Z2008,Z2008⟩,⟨(R u23 Z2802 23),Z7268,(R u23 Z2802 23),(R u23 Z2802 23)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1111,(R Z5302 u106 106),Z1111,Z1111⟩,⟨Z2022,(R (R Z6258 u16 16) u30 30),Z2022,Z2022⟩,⟨Z2818,Z7288,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z232 65),(R Z4231 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1309,(R Z5468 u86 86),Z1309,Z1309⟩,⟨Z2242,(R (R Z6769 u16 16) u92 92),Z2242,Z2242⟩,⟨Z2987,(R Z7424 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u43 Z525 43),Z4504,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),Z5648,(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R Z2485 u128 128),Z6935,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3203,Z7628,Z3203,Z3203⟩⟩,⟨⟨Z924,Z4712,Z924,Z924⟩,⟨(R Z1781 u106 106),(R Z5803 u106 106),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨Z2654,(R Z7139 u30 30),Z2654,Z2654⟩,⟨Z3566,(R Z7782 u30 30),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1161 23),(R Z5324 u86 86),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u8 Z2058 8),Z6462,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2850,(R Z7316 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u23 Z320 23),(R Z4324 u86 86),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1350,(R Z5492 u86 86),Z1350,Z1350⟩,⟨(R u45 Z2299 45),Z6810,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3031 107),(R Z7457 u30 30),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4574,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1584 29),(R Z5687 u106 106),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u113 Z2517 113),(R Z6972 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3258 u128 128),(R Z7657 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z988 u87 87),(R Z5209 u86 86),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1841,Z5844,Z1841,Z1841⟩,⟨Z2675,(R Z7186 u16 16),Z2675,Z2675⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 (R u8 Z1207 8) 23),Z5373,(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨(R Z2100 u72 72),(R (R (R Z6598 u30 30) u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2879,(R Z7341 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u8 Z366 8),(R Z4356 u86 86),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1385,(R Z5508 u86 86),Z1385,Z1385⟩,⟨(R u109 Z2325 109),(R (R Z6868 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3077 u64 64),(R Z7531 u30 30),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z752,Z4620,Z752,Z752⟩,⟨(R (R Z1622 u87 87) u93 93),Z5706,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2551 113),(R Z7003 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3394,(R (R Z7686 u64 64) u128 128),Z3394,Z3394⟩⟩,⟨⟨Z1016,Z5243,Z1016,Z1016⟩,⟨(R u45 Z1904 45),Z5863,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2719 113),Z7219,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3962,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R (R Z1249 u86 86) u87 87),(R Z5439 u86 86),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u43 Z2222 43),Z6734,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2952,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4452,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1424,Z5621,Z1424,Z1424⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6907 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3134 109),(R (R Z7587 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R Z4682 u106 106),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5777 u106 106),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2613 113),(R Z7056 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3462,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),Z5275,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R u102 Z1982 102),Z6070,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u102 Z2774 102),(R (R Z7247 u64 64) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1120 u30 30),Z5306,(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z2038,(R Z6314 u30 30),Z2038,Z2038⟩,⟨Z2830,(R Z7294 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z4244,(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨Z1316,(R Z5472 u86 86),Z1316,Z1316⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6776 u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R Z2996 u106 106),(R (R Z7433 u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u107 Z554 107),Z4554,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1572,Z5663,Z1572,Z1572⟩,⟨(R u49 Z2505 49),Z6942,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3207 u128 128),Z7635,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z933,Z4728,Z933,Z933⟩,⟨(R u43 Z1801 43),Z5808,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2663,(R (R Z7162 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3575,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3847,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1165 23),Z5343,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u8 Z2068 8),Z6486,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2861 u64 64),(R (R Z7322 u16 16) u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4334 u86 86),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1355 u92 92),(R (R Z5496 u86 86) u106 106),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2309 45),Z6821,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3041 107),(R (R Z7467 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4582,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u29 Z1588 29),(R Z5694 u106 106),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2521 113),Z6978,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3263,Z7661,Z3263,Z3263⟩⟩,⟨⟨Z993,(R Z5215 u86 86),Z993,Z993⟩,⟨Z1853,Z5850,Z1853,Z1853⟩,⟨Z2680,Z7191,Z2680,Z2680⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 (R u8 Z1211 8) 23),(R Z5384 u106 106),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6628 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2891 u128 128),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4362 u86 86),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1410 u92 92),Z5595,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2329,(R (R Z6883 u64 64) u128 128),Z2329,Z2329⟩,⟨(R Z3102 u92 92),Z7567,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z758,Z4656,Z758,Z758⟩,⟨(R (R Z1646 u16 16) u30 30),Z5757,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2555 113),(R Z7007 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3433,(R Z7695 u92 92),Z3433,Z3433⟩⟩,⟨⟨Z1022,Z5248,Z1022,Z1022⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5867,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2731,Z7227,Z2731,Z2731⟩,Z3680⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4194 u86 86),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z5444 u86 86),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u107 Z2226 107),(R Z6738 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2960,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u14 Z478 14),Z4464,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u12 Z1429 12),Z5636,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6915,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3145 109),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4686 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5781,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2626,(R Z7086 u30 30),Z2626,Z2626⟩,⟨Z3467,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z5281,(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨(R u102 Z1989 102),Z6102,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2789,(R Z7253 u92 92),Z2789,Z2789⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1152 23),Z5310,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2046,(R (R Z6346 u64 64) u128 128),Z2046,Z2046⟩,⟨(R Z2837 u87 87),(R (R Z7298 u16 16) u30 30),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z4268,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1323,(R Z5477 u86 86),Z1323,Z1323⟩,⟨(R u43 Z2250 43),Z6793,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3005 43),Z7440,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4566 u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1576 29),Z5668,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2509 113),Z6960,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3232 u64 64),(R Z7644 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u23 Z953 23),Z5196,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u107 Z1818 107),Z5812,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2667,(R Z7175 u16 16),Z2667,Z2667⟩,⟨Z3591,(R (R Z7814 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1170 23),Z5349,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u102 Z2078 102),(R Z6554 u92 92),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R Z2866 u64 64),(R Z7327 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4346 u86 86) u106 106),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1359 u92 92),(R Z5500 u86 86),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2315 109),(R (R Z6838 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3047,(R Z7491 u92 92),Z3047,Z3047⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R Z4597 u106 106),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R u23 Z1592 23),Z5698,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2526 49),Z6984,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3324,(R (R Z7666 u64 64) u128 128),Z3324,Z3324⟩⟩,⟨⟨Z1001,(R Z5219 u86 86),Z1001,Z1001⟩,⟨Z1875,(R Z5855 u106 106),Z1875,Z1875⟩,⟨(R u49 Z2688 49),Z7200,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1215 8),(R Z5404 u106 106),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2178,(R (R Z6698 u64 64) u128 128),Z2178,Z2178⟩,⟨(R u113 Z2928 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4366 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u12 Z1416 12),Z5610,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2335 45),(R Z6892 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3108 45),Z7574,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z774,(R Z4673 u106 106),Z774,Z774⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5768 u106 106),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2575,(R (R Z7015 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3439,Z7708,Z3439,Z3439⟩⟩,⟨⟨Z1031,Z5255,Z1031,Z1031⟩,⟨(R u109 Z1931 109),(R Z5991 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2749,Z7234,Z2749,Z2749⟩,Z3688⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z4206,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1278,(R Z5449 u86 86),Z1278,Z1278⟩,⟨(R u107 Z2230 107),(R (R Z6747 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2968,Z7411,Z2968,Z2968⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4489 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u12 Z1433 12),(R Z5640 u106 106),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R Z2457 u16 16),(R Z6920 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7600 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4691 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5785,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2645,(R Z7098 u30 30),Z2645,Z2645⟩,⟨Z3498,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z1096,Z5294,Z1096,Z1096⟩,⟨(R u102 Z1993 102),(R (R Z6230 u64 64) u128 128),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2795,(R Z7262 u30 30),Z2795,Z2795⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1156 23),(R Z5317 u86 86),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2054,(R (R Z6446 u64 64) u128 128),Z2054,Z2054⟩,⟨Z2841,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z4296,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨Z1339,(R (R Z5488 u86 86) u106 106),Z1339,Z1339⟩,⟨(R u107 Z2274 107),(R (R Z6805 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3016 43),(R Z7449 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4570,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u23 Z1580 23),Z5673,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2513 113),Z6967,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3237,(R Z7653 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R Z983 u87 87),Z5203,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1833,(R Z5839 u106 106),Z1833,Z1833⟩,⟨Z2671,(R (R Z7179 u16 16) u30 30),Z2671,Z2671⟩,⟨Z3613,(R (R Z7845 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1203 23),(R Z5357 u106 106),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u102 Z2086 102),(R Z6574 u30 30),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2872,(R Z7332 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u8 Z359 8),(R Z4350 u86 86),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1365,(R Z5504 u86 86),Z1365,Z1365⟩,⟨(R u109 Z2321 109),(R Z6851 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3067,(R Z7503 u30 30),Z3067,Z3067⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4604,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1617,Z5702,Z1617,Z1617⟩,⟨(R u49 Z2530 49),(R Z6997 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3337,(R (R Z7677 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z1005,Z5237,Z1005,Z1005⟩,⟨Z1887,(R Z5859 u106 106),Z1887,Z1887⟩,⟨(R u113 Z2712 113),Z7215,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3653⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨(R u8 Z1220 8),(R Z5431 u86 86),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2213 43),(R Z6715 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2942,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z449 65),Z4444,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1420,Z5614,Z1420,Z1420⟩,⟨(R u109 Z2358 109),Z6902,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3119 45),(R Z7579 u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R (R Z824 u72 72) u76 76) u78 78),(R Z4677 u106 106),(R (R (R Z824 u72 72) u76 76) u78 78),(R (R (R Z824 u72 72) u76 76) u78 78)⟩,⟨Z1659,Z5773,Z1659,Z1659⟩,⟨(R u113 Z2603 113),Z7047,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3455,(R (R Z7732 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R Z1039 u92 92),(R Z5271 u106 106),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u102 Z1975 102),(R Z6040 u16 16),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2763 102),(R Z7239 u30 30),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4220,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,(R Z5453 u86 86),Z1304,Z1304⟩,⟨(R u107 Z2236 107),Z6761,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2976,Z7415,Z2976,Z2976⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4494,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z5644,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨Z2479,(R Z6928 u16 16),Z2479,Z2479⟩,⟨Z3189,Z7608,Z3189,Z3189⟩⟩,⟨⟨Z905,Z4700,Z905,Z905⟩,⟨(R Z1756 u38 38),Z5799,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2650,Z7125,Z2650,Z2650⟩,⟨Z3553,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3553,Z3553⟩⟩,⟨⟨Z1102,(R Z5298 u106 106),Z1102,Z1102⟩,⟨Z2017,(R Z6241 u16 16),Z2017,Z2017⟩,⟨Z2804,(R (R Z7271 u64 64) u128 128),Z2804,Z2804⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,Z5303,Z1114,Z1114⟩,⟨Z2025,(R Z6270 u16 16),Z2025,Z2025⟩,⟨Z2819,(R (R Z7289 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z237 65),(R Z4232 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1310,(R Z5469 u86 86),Z1310,Z1310⟩,⟨(R u43 Z2243 43),(R (R Z6770 u16 16) u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2990,(R Z7425 u30 30),Z2990,Z2990⟩⟩,⟨⟨(R u43 Z530 43),Z4506,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5649,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R Z2486 u128 128),(R Z6936 u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3204,(R (R Z7629 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R Z930 u86 86),Z4716,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1784,(R Z5804 u106 106),Z1784,Z1784⟩,⟨Z2659,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2659,Z2659⟩,⟨Z3570,(R Z7784 u30 30),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1162 23),(R Z5325 u86 86),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u8 Z2059 8),Z6464,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2852,(R Z7317 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z341,(R Z4330 u86 86),Z341,Z341⟩,⟨Z1351,(R Z5493 u86 86),Z1351,Z1351⟩,⟨(R u45 Z2300 45),Z6812,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3033 107),(R Z7459 u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4575,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1585 29),Z5689,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u113 Z2518 113),(R Z6973 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3260 u128 128),(R Z7658 u30 30),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z989,(R Z5210 u86 86),Z989,Z989⟩,⟨Z1847,Z5845,Z1847,Z1847⟩,⟨Z2676,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2676,Z2676⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1208 23),Z5375,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2882,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u8 Z369 8),(R Z4357 u86 86),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1407 u92 92),(R Z5592 u106 106),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2326 109),(R (R Z6873 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3099 u128 128),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z753,(R Z4649 u106 106),Z753,Z753⟩,⟨(R (R Z1624 u87 87) u93 93),Z5754,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2552 113),(R Z7004 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3395,(R (R Z7687 u64 64) u128 128),Z3395,Z3395⟩⟩,⟨⟨Z1018,Z5244,Z1018,Z1018⟩,⟨(R u45 Z1905 45),Z5864,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2720 113),Z7223,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4189,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R Z5440 u86 86),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u43 Z2223 43),Z6735,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2957,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4454,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u12 Z1425 12),Z5622,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6908 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3137 109),(R (R Z7588 u30 30) u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R (R Z829 u72 72) u76 76) u78 78),(R Z4683 u106 106),(R (R (R Z829 u72 72) u76 76) u78 78),(R (R (R Z829 u72 72) u76 76) u78 78)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5778 u106 106),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2614 113),(R Z7062 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3463,(R Z7742 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u29 (R u23 Z1056 23) 29),Z5276,(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨(R u102 Z1985 102),Z6072,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u102 Z2777 102),(R (R Z7248 u30 30) u92 92),(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1149 23),Z5307,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2041,Z6318,Z2041,Z2041⟩,⟨Z2834,(R Z7295 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u14 Z255 14),Z4248,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1317,(R Z5474 u86 86),Z1317,Z1317⟩,⟨(R u43 Z2247 43),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2997 u106 106),(R Z7434 u92 92),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u107 Z556 107),Z4556,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 Z1573 29),Z5665,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u113 Z2506 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3208 u128 128),Z7639,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z934 u86 86),Z4732,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u43 Z1804 43),Z5809,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2664,Z7167,Z2664,Z2664⟩,⟨Z3582,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3849,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1166 23),(R Z5346 u106 106),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u8 Z2069 8),(R (R Z6490 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2862 u64 64),(R (R Z7323 u16 16) u30 30),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4336 u86 86),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1356 u92 92),(R (R Z5497 u86 86) u106 106),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6823,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u107 Z3042 107),(R (R Z7485 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4584,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u23 Z1589 23),(R Z5695 u106 106),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2523 49),Z6980,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3317,Z7663,Z3317,Z3317⟩⟩,⟨⟨Z998,(R (R Z5216 u86 86) u106 106),Z998,Z998⟩,⟨Z1856,Z5852,Z1856,Z1856⟩,⟨Z2681,(R Z7192 u92 92),Z2681,Z2681⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1212,Z5385,Z1212,Z1212⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6638,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2892 u128 128),(R (R (R Z7353 u16 16) u30 30) u92 92),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4363 u86 86),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R Z1411 u92 92),Z5596,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2330 45),(R Z6885 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7568 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z762,Z4664,Z762,Z762⟩,⟨(R (R Z1647 u30 30) u64 64),Z5758,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2556 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3434,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z1025,(R Z5252 u106 106),Z1025,Z1025⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5868,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2734,(R Z7228 u92 92),Z2734,Z2734⟩,Z3683⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4195 u86 86),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1254,(R Z5445 u86 86),Z1254,Z1254⟩,⟨(R u107 Z2227 107),(R Z6739 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2962,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4476,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u12 Z1430 12),Z5637,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6916 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3153 u93 93),(R Z7597 u30 30),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4687 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5782,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2628,Z7091,Z2628,Z2628⟩,⟨Z3491,(R (R (R Z7758 u64 64) u92 92) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z5282,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u102 Z1990 102),Z6186,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u23 Z2791 23),(R Z7255 u92 92),(R u23 Z2791 23),(R u23 Z2791 23)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1153 23),Z5312,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2047,(R (R Z6347 u64 64) u128 128),Z2047,Z2047⟩,⟨(R Z2838 u87 87),(R Z7299 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z300,Z4276,Z300,Z300⟩,⟨Z1327,(R Z5478 u86 86),Z1327,Z1327⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6794,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u43 Z3007 43),Z7442,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4567 u106 106),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u23 Z1577 23),Z5669,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2510 113),(R Z6961 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3234 u64 64),(R Z7647 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u23 Z954 23),Z5198,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u107 Z1819 107),Z5813,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2668,(R Z7176 u16 16),Z2668,Z2668⟩,⟨Z3594,(R (R Z7816 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1172 23),Z5351,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2080,(R (R (R Z6566 u64 64) u92 92) u128 128),Z2080,Z2080⟩,⟨Z2867,(R Z7328 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4347 u86 86) u106 106),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1360,(R Z5501 u86 86),Z1360,Z1360⟩,⟨(R u109 Z2316 109),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3052,(R Z7492 u30 30),Z3052,Z3052⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R Z4598 u106 106),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1604,Z5699,Z1604,Z1604⟩,⟨(R u49 Z2527 49),Z6988,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3325,(R (R Z7672 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z1002,(R Z5220 u86 86),Z1002,Z1002⟩,⟨Z1884,(R Z5856 u106 106),Z1884,Z1884⟩,⟨(R u49 Z2693 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1216,(R Z5407 u106 106),Z1216,Z1216⟩,⟨Z2179,(R (R Z6710 u64 64) u128 128),Z2179,Z2179⟩,⟨(R u113 Z2930 113),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4368 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1417,(R Z5611 u106 106),Z1417,Z1417⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6895,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u45 Z3113 45),Z7576,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z775,(R Z4674 u106 106),Z775,Z775⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5770,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2576 49),(R (R Z7033 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3451,(R (R Z7711 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z1034,Z5256,Z1034,Z1034⟩,⟨(R u109 Z1936 109),(R Z5994 u30 30),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2757 u38 38),Z7236,(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3707⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z4208,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1284,(R Z5450 u86 86),Z1284,Z1284⟩,⟨(R u107 Z2232 107),(R Z6748 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2970,Z7412,Z2970,Z2970⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4490 u106 106),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1435,(R Z5641 u106 106),Z1435,Z1435⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6922 u16 16) u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7601 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4692 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1731,Z5786,Z1731,Z1731⟩,⟨Z2646,(R Z7109 u30 30),Z2646,Z2646⟩,⟨Z3528,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3528,Z3528⟩⟩,⟨⟨Z1098,Z5295,Z1098,Z1098⟩,⟨(R u102 Z1994 102),(R Z6234 u16 16),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u23 Z2796 23),(R Z7263 u30 30),(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3827,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1158 23),(R Z5318 u86 86),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2055,(R (R Z6448 u64 64) u128 128),Z2055,Z2055⟩,⟨Z2844,(R Z7307 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u8 Z309 8),(R Z4318 u86 86),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1340,(R Z5489 u86 86),Z1340,Z1340⟩,⟨(R u107 Z2276 107),Z6806,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3018 43),(R Z7451 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4571,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u23 Z1581 23),(R Z5674 u106 106),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2514 113),Z6969,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3248,(R Z7654 u30 30),Z3248,Z3248⟩⟩,⟨⟨(R Z984 u87 87),Z5205,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1837,(R Z5840 u106 106),Z1837,Z1837⟩,⟨Z2672,(R Z7180 u16 16),Z2672,Z2672⟩,⟨Z3614,(R (R Z7847 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 (R u8 Z1204 8) 23),Z5358,(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨(R u102 Z2087 102),(R Z6578 u30 30),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2873,(R (R Z7334 u16 16) u30 30),Z2873,Z2873⟩⟩,⟨⟨(R u8 Z360 8),(R Z4351 u86 86),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1371,(R Z5505 u86 86),Z1371,Z1371⟩,⟨(R u109 Z2322 109),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3073 u64 64),Z7508,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4608,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z1619 u87 87) u93 93),Z5703,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3339,(R (R Z7681 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z1006,Z5238,Z1006,Z1006⟩,⟨Z1888,(R Z5860 u106 106),Z1888,Z1888⟩,⟨(R u113 Z2713 113),Z7216,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3886,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u8 Z1221 8),(R Z5433 u86 86),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2214 43),Z6719,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2946,(R Z7373 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z459,(R Z4446 u106 106),Z459,Z459⟩,⟨(R u12 Z1421 12),Z5615,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6904,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7580,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),(R Z4679 u106 106),(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R Z825 u72 72) u76 76) u78 78)⟩,⟨Z1665,(R Z5774 u106 106),Z1665,Z1665⟩,⟨(R u113 Z2604 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3456,(R (R Z7733 u30 30) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R Z1040 u92 92),Z5272,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u102 Z1979 102),(R Z6062 u92 92),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u102 Z2768 102),Z7240,(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4228,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1305 u93 93),(R Z5464 u86 86),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2238 107),(R (R Z6763 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2979,Z7419,Z2979,Z2979⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4496,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z5645,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R Z2482 u128 128),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3191,Z7610,Z3191,Z3191⟩⟩,⟨⟨Z906,Z4702,Z906,Z906⟩,⟨(R u102 Z1769 102),Z5800,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2651,(R (R Z7128 u30 30) u92 92),Z2651,Z2651⟩,⟨Z3559,(R Z7776 u30 30),Z3559,Z3559⟩⟩,⟨⟨Z1105,(R Z5299 u106 106),Z1105,Z1105⟩,⟨Z2018,(R Z6244 u16 16),Z2018,Z2018⟩,⟨(R u23 Z2807 23),Z7281,(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1117 u30 30),Z5304,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z2032,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2032,Z2032⟩,⟨Z2821,(R (R Z7291 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z239 65),Z4236,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1311,(R Z5470 u86 86),Z1311,Z1311⟩,⟨(R u43 Z2244 43),(R Z6773 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2993 u106 106),Z7426,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u43 Z531 43),Z4508,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),Z5650,(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u49 Z2490 49),(R Z6937 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3205 u128 128),(R (R Z7632 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z931 u86 86),Z4720,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u43 Z1789 43),(R Z5805 u106 106),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2661,(R (R Z7151 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3572,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3842,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z1163 23),(R Z5326 u86 86),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2066,Z6466,Z2066,Z2066⟩,⟨Z2853,(R Z7320 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z344,(R Z4332 u86 86),Z344,Z344⟩,⟨Z1353,(R (R Z5494 u86 86) u106 106),Z1353,Z1353⟩,⟨(R u45 Z2306 45),(R Z6819 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3035 107),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4576,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u29 (R u23 Z1586 23) 29),Z5691,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u113 Z2519 113),Z6974,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3261 u128 128),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z990,(R Z5212 u86 86),Z990,Z990⟩,⟨Z1849,Z5847,Z1849,Z1849⟩,⟨Z2677,Z7189,Z2677,Z2677⟩,Z3619⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨(R u23 (R u8 Z1209 8) 23),Z5377,(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6606,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z2888 u128 128),(R (R Z7343 u16 16) u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4360 u86 86),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1408 u92 92),Z5593,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2327 109),(R (R Z6877 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7545 u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z755,(R Z4651 u106 106),Z755,Z755⟩,⟨Z1625,(R Z5755 u106 106),Z1625,Z1625⟩,⟨(R u113 Z2553 113),(R Z7005 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3399,(R (R Z7688 u30 30) u92 92),Z3399,Z3399⟩⟩,⟨⟨Z1019,Z5245,Z1019,Z1019⟩,⟨(R u45 Z1910 45),Z5865,(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨(R u113 Z2725 113),Z7225,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4191,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R Z5441 u86 86),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u43 Z2224 43),Z6736,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2958,(R Z7388 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u12 Z475 12),Z4461,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1426,Z5623,Z1426,Z1426⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6909,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3139 109),(R Z7593 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4684 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1678,Z5779,Z1678,Z1678⟩,⟨(R u113 Z2616 113),(R Z7065 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3464,(R Z7744 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),(R Z5279 u106 106),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨(R u102 Z1986 102),Z6094,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R Z2782 u86 86),(R Z7249 u92 92),(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1150 23),Z5308,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2043,Z6320,Z2043,Z2043⟩,⟨(R Z2835 u87 87),(R Z7296 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z4252,(R u14 (R u8 Z258 8) 14),(R u14 (R u8 Z258 8) 14)⟩,⟨Z1321,(R (R Z5475 u86 86) u106 106),Z1321,Z1321⟩,⟨(R u43 Z2248 43),(R Z6784 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2998 u106 106),(R Z7435 u30 30),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u107 Z557 107),Z4564,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 (R u23 Z1574 23) 29),(R Z5666 u106 106),(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u113 Z2507 113),Z6956,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3210 u128 128),(R (R Z7642 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z936,(R Z5193 u86 86),Z936,Z936⟩,⟨Z1807,Z5810,Z1807,Z1807⟩,⟨Z2665,(R (R Z7171 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3586,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1167 23),Z5347,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u102 Z2076 102),(R (R Z6492 u64 64) u128 128),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R Z2864 u64 64),(R Z7324 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4341 u86 86),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R Z1357 u92 92),(R (R Z5498 u86 86) u106 106),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2313 109),(R (R Z6828 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3044 107),(R (R Z7488 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4588,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u23 Z1590 23),(R Z5696 u106 106),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2524 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,Z7664,Z3318,Z3318⟩⟩,⟨⟨Z999,(R Z5217 u86 86),Z999,Z999⟩,⟨Z1862,(R Z5853 u106 106),Z1862,Z1862⟩,⟨(R u49 Z2682 49),(R Z7193 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1213 8),Z5387,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2175,(R (R Z6650 u64 64) u128 128),Z2175,Z2175⟩,⟨(R u49 Z2902 49),(R (R Z7354 u16 16) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4364 u86 86),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1412,Z5597,Z1412,Z1412⟩,⟨(R u45 Z2332 45),Z6887,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7569 u30 30),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z772,Z4668,Z772,Z772⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5759,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2557 113),Z7012,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3436,(R Z7697 u30 30),Z3436,Z3436⟩⟩,⟨⟨Z1027,Z5253,Z1027,Z1027⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5869,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2736,(R Z7229 u30 30),Z2736,Z2736⟩,Z3684⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4196 u86 86),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1255 29),(R Z5447 u86 86),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u107 Z2228 107),Z6740,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2963,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4480,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1431,(R Z5638 u106 106),Z1431,Z1431⟩,⟨Z2435,(R Z6917 u16 16),Z2435,Z2435⟩,⟨Z3158,(R Z7598 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4688 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5783,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2633,Z7092,Z2633,Z2633⟩,⟨Z3495,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R (R Z1093 u86 86) u93 93),Z5283,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u102 Z1991 102),(R Z6198 u30 30),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2792,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2792,Z2792⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1154 23),(R Z5314 u86 86),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2048,(R (R Z6348 u64 64) u128 128),Z2048,Z2048⟩,⟨(R Z2839 u87 87),(R Z7303 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u8 Z302 8),Z4280,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R Z1330 u30 30),(R Z5479 u86 86),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6798,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u43 Z3009 43),(R (R Z7443 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4568 u106 106),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1578,Z5670,Z1578,Z1578⟩,⟨(R u113 Z2511 113),(R Z6962 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3235 u64 64),(R Z7648 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z960,Z5199,Z960,Z960⟩,⟨(R u107 Z1827 107),Z5814,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2669,(R Z7177 u16 16),Z2669,Z2669⟩,⟨Z3595,(R (R Z7817 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1201,Z5354,Z1201,Z1201⟩,⟨Z2081,(R (R (R Z6567 u64 64) u92 92) u128 128),Z2081,Z2081⟩,⟨Z2869,(R Z7330 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4348 u86 86) u106 106),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1361,(R Z5502 u86 86),Z1361,Z1361⟩,⟨(R u109 Z2317 109),(R Z6849 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3056,(R (R Z7500 u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨Z724,(R Z4599 u106 106),Z724,Z724⟩,⟨Z1605,Z5700,Z1605,Z1605⟩,⟨(R u49 Z2528 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3327,Z7673,Z3327,Z3327⟩⟩,⟨⟨Z1003,(R Z5221 u86 86),Z1003,Z1003⟩,⟨Z1885,(R Z5857 u106 106),Z1885,Z1885⟩,⟨(R u49 Z2700 49),Z7204,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1217 8),Z5410,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u43 Z2211 43),Z6713,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u113 Z2934 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4422,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1418,Z5612,Z1418,Z1418⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6898,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7577 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z776,(R Z4675 u106 106),Z776,Z776⟩,⟨Z1653,Z5771,Z1653,Z1653⟩,⟨(R u49 Z2579 49),(R (R Z7036 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3452,Z7728,Z3452,Z3452⟩⟩,⟨⟨(R Z1036 u92 92),Z5257,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u102 Z1970 102),Z6034,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2759 u38 38),(R (R Z7237 u64 64) u128 128),(R Z2759 u38 38),(R Z2759 u38 38)⟩,Z3708⟩⟩,⟨⟨⟨Z194,Z4214,Z194,Z194⟩,⟨(R Z1301 u93 93),(R Z5451 u86 86),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2233 107),(R Z6754 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2971,(R Z7413 u92 92),Z2971,Z2971⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4491 u106 106),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1477 29),(R Z5642 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6923 u16 16) u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7603 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z883,Z4696,Z883,Z883⟩,⟨(R Z1754 u38 38),Z5787,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2647,Z7112,Z2647,Z2647⟩,⟨Z3531,(R Z7770 u30 30),Z3531,Z3531⟩⟩,⟨⟨Z1099,Z5296,Z1099,Z1099⟩,⟨(R u102 Z1995 102),(R Z6236 u16 16),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u23 Z2797 23),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1159 23),(R (R Z5321 u86 86) u106 106),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u8 Z2056 8),(R Z6454 u92 92),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2846,(R Z7308 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R Z4320 u86 86),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1342,(R Z5490 u86 86),Z1342,Z1342⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6808 u92 92),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u43 Z3019 43),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4572,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1582,Z5676,Z1582,Z1582⟩,⟨(R u113 Z2515 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3250,(R Z7655 u30 30),Z3250,Z3250⟩⟩,⟨⟨(R Z985 u87 87),Z5206,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1838,(R Z5841 u106 106),Z1838,Z1838⟩,⟨Z2673,(R Z7184 u16 16),Z2673,Z2673⟩,⟨Z3615,(R (R Z7850 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1205 23),Z5359,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u102 Z2089 102),(R Z6586 u30 30),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2876,(R Z7339 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u8 Z363 8),(R Z4352 u86 86),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1383,(R Z5506 u86 86),Z1383,Z1383⟩,⟨(R u109 Z2323 109),Z6857,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3075 u64 64),(R (R Z7511 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4612,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1620 u87 87) u93 93),Z5704,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2549 113),(R Z7001 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3392,Z7682,Z3392,Z3392⟩⟩,⟨⟨Z1008,Z5240,Z1008,Z1008⟩,⟨Z1889,(R Z5861 u106 106),Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R Z7217 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3906,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1245,(R (R Z5437 u86 86) u106 106),Z1245,Z1245⟩,⟨(R u43 Z2216 43),(R Z6722 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2947,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4448 u106 106),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1422,Z5616,Z1422,Z1422⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6905,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7584,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z4680 u106 106),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5775 u106 106),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2605 113),(R Z7054 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3458,(R (R Z7738 u30 30) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R Z1041 u92 92),Z5273,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u102 Z1980 102),(R Z6064 u92 92),(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2771,Z7244,Z2771,Z2771⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4229 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1306 u93 93),(R Z5466 u86 86),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2240 107),(R Z6766 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2983,(R (R Z7422 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4497,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u29 (R Z1492 u13 13) 29),Z5646,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨Z2483,Z6933,Z2483,Z2483⟩,⟨Z3193,(R (R Z7611 u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z908,Z4704,Z908,Z908⟩,⟨(R u102 Z1770 102),Z5801,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨Z2652,(R Z7134 u92 92),Z2652,Z2652⟩,⟨Z3560,(R Z7777 u30 30),Z3560,Z3560⟩⟩,⟨⟨Z1107,(R Z5300 u106 106),Z1107,Z1107⟩,⟨Z2020,(R Z6248 u16 16),Z2020,Z2020⟩,⟨Z2815,(R (R Z7282 u64 64) u128 128),Z2815,Z2815⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30861 ok30861)
