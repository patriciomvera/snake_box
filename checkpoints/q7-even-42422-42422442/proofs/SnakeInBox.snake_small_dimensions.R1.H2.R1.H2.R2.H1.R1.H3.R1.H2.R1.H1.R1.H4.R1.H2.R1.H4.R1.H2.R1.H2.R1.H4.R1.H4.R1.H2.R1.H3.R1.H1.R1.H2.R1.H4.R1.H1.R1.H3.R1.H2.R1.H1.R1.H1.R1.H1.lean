import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s35206 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227955) (lf 1153025969217847332) (lf 57349)) (node (lf 25841409253391) (lf 12885524544) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458639373) (lf 1004393985764278284) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788193594314408036) (lf 8559928836122088685576) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13422895236) (lf 3228003) (lf 8781713125362212110384) (lf 13422895236)) (node (lf 93696104730989123407757334) (lf 1008908577555300392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 1044951121959649300) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057660081) (lf 1153055654153191432) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14295408787) (lf 1335372) (lf 1153051262549065832) (lf 14295408787)) (node (lf 1423205656265465914) (lf 1116994970222805038) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6510321749) (lf 1099000915765919782) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543862660726840) (lf 1153051256509267982) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1035927981061849222) (lf 1117009268907638868) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377215173) (lf 9298113881832055013440) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 1044957721445335096) (lf 15369543845) (lf 15369543845)) (node (lf 1157563659344150720) (lf 140749435043890) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1597575) (lf 3408193) (lf 8707691956389057855526) (lf 1597575)) (node (lf 62125695688745) (lf 15033172044) (lf 62125695688745) (lf 62125695688745)) (node (lf 131405666967695) (lf 1004417075508805644) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 1098966279136378888) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3162479) (lf 7674701319752812838968) (lf 1155085)) (node (lf 135802505322663) (lf 123151745384488) (lf 135802505322663) (lf 135802505322663)) (node (lf 581655) (lf 14161281084) (lf 581655) (lf 581655)) (node (lf 16577896691) (lf 7674638245168773726220) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269899) (lf 123158389325864) (lf 1269899) (lf 1269899)) (node (lf 4228341807) (lf 1117015860944044078) (lf 4228341807) (lf 4228341807)) (node (lf 141302345441441) (lf 1062965521945559082) (lf 141302345441441) (lf 141302345441441)) (node (lf 9445854496202495295672) (lf 747687708834709540) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 57727112224777) (lf 14227767336) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 1117024657037197388) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 134154579509308) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3449251) (lf 1044939577892864062) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 1153025969620500522) (lf 4630814725)) (node (lf 11289920815357227327522) (lf 136355548954736) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 5436465225) (lf 950356287928270862) (lf 5436465225) (lf 5436465225)) (node (lf 131407344877774) (lf 792708305234821128) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 113259295359110) (lf 3408249) (lf 140751447654460) (lf 113259295359110)) (node (lf 1405189058732695592) (lf 102266124582958) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 2023575) (lf 1004400584444756004) (lf 2023575) (lf 2023575)) (node (lf 139104933028083) (lf 87970460172302) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 157234323701774) (lf 138549404860462) (lf 157234323701774) (lf 157234323701774)) (node (lf 35738356228145) (lf 864793388137316410) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925349) (lf 1004410480854859824) (lf 1925349) (lf 1925349)) (node (lf 68727732084845) (lf 91270203015206) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 837764100167843978) (lf 16912842876) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912455614601) (lf 950350789967396872) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915977) (lf 1098994320709419076) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293461) (lf 1071984265401319528) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 7674701315354766327856) (lf 10134560903)) (node (lf 16443187365) (lf 113254932529192) (lf 16443187365) (lf 16443187365)) (node (lf 132506252353743) (lf 1098994317085540366) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312604388730732592) (lf 140746615652360) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1225023082331226120) (lf 3506559) (lf 1153052359242137662) (lf 1225023082331226120)) (node (lf 94905178124558541550665754) (lf 138550008840268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007709) (lf 1004400584578973734) (lf 1007709) (lf 1007709)) (node (lf 8121147447) (lf 1153018271159943182) (lf 8121147447) (lf 8121147447))) (node (node (lf 1315106069256880132) (lf 1116999922857476160) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1153027620231119024) (lf 9298113878533520130106) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047258149) (lf 950367285460631602) (lf 7047258149) (lf 7047258149)) (node (lf 210014909153342) (lf 140748898172970) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 1062946280693907620) (lf 113261912113206) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560262142083443769480) (lf 1004417075240370184) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7181262891) (lf 1071986468652433516) (lf 7181262891) (lf 7181262891)) (node (lf 3227943) (lf 8781397866791225835556) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155655) (lf 3506487) (lf 8707908128071660404772) (lf 155655)) (node (lf 61026049810447) (lf 131954281152576) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827885064449117683724) (lf 1004399483322499084) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091627) (lf 747685508200841224) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2885804043) (lf 3178857) (lf 1153055656837546032) (lf 2885804043)) (node (lf 135802102669491) (lf 900825483422728232) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 1098994317488193556) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419117745) (lf 7674485122781442850828) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14295408773) (lf 13825065027) (lf 1153055660864077932) (lf 14295408773)) (node (lf 173731159212093) (lf 1135012667535654958) (lf 173731159212093) (lf 173731159212093)) (node (lf 8389369941) (lf 950357389318963242) (lf 8389369941) (lf 8389369941)) (node (lf 141303956299961) (lf 747685509006147604) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 57727112241189) (lf 1135030264486920288) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026930679425286276) (lf 1080973869248512072) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986815079) (lf 1071979319209607224) (lf 7986815079) (lf 7986815079)) (node (lf 3162371) (lf 936849888300892216) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3547567) (lf 8560145025396877279270) (lf 1597587)) (node (lf 4362477609) (lf 116562057658446) (lf 4362477609) (lf 4362477609)) (node (lf 131405532684431) (lf 1062972117002059788) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584210991) (lf 6789140484234552836104) (lf 7584210991) (lf 7584210991))) (node (node (lf 11610988683) (lf 3408241) (lf 8707800052675719594040) (lf 11610988683)) (node (lf 9076626847213796245654) (lf 1008919572671741992) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827033) (lf 122609506451536) (lf 1827033) (lf 1827033)) (node (lf 16846315699) (lf 7674674273965792755724) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805797013) (lf 107214867365946) (lf 10805797013) (lf 10805797013)) (node (lf 516151) (lf 837769591349788726) (lf 516151) (lf 516151)) (node (lf 1153045214564909216) (lf 1098994318964588586) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1007731) (lf 855774099891798052) (lf 1007731) (lf 1007731))) (node (node (lf 57728185999369) (lf 16912449576) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 9298239993616737894484) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 1004410481794383934) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178765) (lf 140750240350270) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 7010564485504485965872) (lf 13221568645)) (node (lf 12282388627) (lf 100067101294632) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 1004403881503293454) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946225) (lf 1153018270757289992) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1006739465) (lf 3187075) (lf 140753461166140) (lf 1006739465)) (node (lf 16711688377) (lf 1116992774689718326) (lf 16711688377) (lf 16711688377)) (node (lf 5973385289) (lf 1004407181514620964) (lf 5973385289) (lf 5973385289)) (node (lf 16443662549) (lf 1044923084010487822) (lf 16443662549) (lf 16443662549))) (node (node (lf 303139) (lf 900827140340645946) (lf 303139) (lf 303139)) (node (lf 1441187619047669808) (lf 9298023806540972556346) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925351) (lf 1044951123838697520) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675347548) (lf 1044926383753330726) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1053944578863022218) (lf 13422362670) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912455598217) (lf 950356287525617672) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803273) (lf 1062972121565462608) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440927) (lf 1099008062188847212) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 1153025970023153712) (lf 11208351879)) (node (lf 134152768077988) (lf 837769590141796392) (lf 134152768077988) (lf 134152768077988)) (node (lf 131956429430990) (lf 1004393986301149204) (lf 131956429430990) (lf 131956429430990)) (node (lf 132507192107185) (lf 1153025967338799112) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3422724115) (lf 1409187) (lf 1153049061109858372) (lf 3422724115)) (node (lf 138001528610995) (lf 1080987067414872160) (lf 138001528610995) (lf 138001528610995)) (node (lf 1007643) (lf 122606687060006) (lf 1007643) (lf 1007643)) (node (lf 16712130803) (lf 936826793187835918) (lf 16712130803) (lf 16712130803))) (node (node (lf 1368103) (lf 927851487487967304) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 9298239979323086733370) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1044957721042681906) (lf 7852564549) (lf 7852564549)) (node (lf 141304224751857) (lf 855780696961564720) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1062946280693858444) (lf 136351656640566) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7181279307) (lf 1062972116733624328) (lf 7181279307) (lf 7181279307)) (node (lf 15906726059) (lf 140753327874156) (lf 15906726059) (lf 15906726059)) (node (lf 3162411) (lf 7010555471708161441828) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3277113) (lf 1153055656032239652) (lf 1106053)) (node (lf 61027123585039) (lf 113263120072776) (lf 61027123585039) (lf 61027123585039)) (node (lf 61028331806735) (lf 1004403881369075724) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823917) (lf 828750301493657608) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10403029131) (lf 3309929) (lf 7674701316454277955634) (lf 10403029131)) (node (lf 101717107859607) (lf 1080969471201902632) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 122606687879206) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445818464107209818288) (lf 828750301762093068) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 450583) (lf 16107462768) (lf 450583) (lf 450583)) (node (lf 4362592311) (lf 136347495530542) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 950363986388828202) (lf 1843297) (lf 1843297)) (node (lf 141303956185305) (lf 1044923084413141012) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 31338833174537) (lf 1409064) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302198343) (lf 9298113886230101524552) (lf 5302198343) (lf 5302198343)) (node (lf 16040927463) (lf 116011630624828) (lf 16040927463) (lf 16040927463)) (node (lf 3252619) (lf 104464342564924) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 1153052357631524902) (lf 1409359877)) (node (lf 11216124835161333678120) (lf 138552290541646) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8781650092566125265038) (lf 140751649472524) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110620845065368920025317422) (lf 6494001586253917896712) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 122891) (lf 3178869) (lf 8781713129760258621496) (lf 122891)) (node (lf 35737953558569) (lf 1117009263874179112) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728711) (lf 134155385176180) (lf 1728711) (lf 1728711)) (node (lf 66528306159701) (lf 1153035863212032012) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 87971266199692) (lf 123158389948512) (lf 87971266199692) (lf 87971266199692)) (node (lf 105565935583414) (lf 1008906378532192310) (lf 105565935583414) (lf 105565935583414)) (node (lf 876645) (lf 950357389721616432) (lf 876645) (lf 876645)) (node (lf 8255266875) (lf 1062939682751217700) (lf 8255266875) (lf 8255266875))) (node (node (lf 10994736881380318601250) (lf 12886310976) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 57729796874249) (lf 950336496316022792) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487820872) (lf 1062972120357503038) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375377) (lf 1098986071956291652) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074183301) (lf 3490127) (lf 8560118009296671146032) (lf 11074183301)) (node (lf 8929061901273685835922) (lf 131952938975272) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510223437) (lf 950367283044712462) (lf 6510223437) (lf 6510223437)) (node (lf 62129722695761) (lf 8560090965708674318344) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435940873) (lf 3416479) (lf 1153029269497610302) (lf 5435940873)) (node (lf 34638710399019) (lf 1080966176693944378) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901705) (lf 1071979317867429924) (lf 8120901705) (lf 8120901705)) (node (lf 16712114405) (lf 140748226936846) (lf 16712114405) (lf 16712114405))) (node (node (lf 1351843) (lf 1080971125435793466) (lf 1351843) (lf 1351843)) (node (lf 106115691323553) (lf 9298059835337991585850) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925315) (lf 1071979318672736304) (lf 1925315) (lf 1925315)) (node (lf 139105067245805) (lf 140748629737510) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 95119232770189) (lf 15033172014) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668971721) (lf 950360685572194312) (lf 128107668971721) (lf 128107668971721)) (node (lf 1117020816129425608) (lf 1062977069569114216) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178789) (lf 140753864228980) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 8560226095687728234544) (lf 7305658333200028598407)) (node (lf 1499191) (lf 1008906378532012072) (lf 1499191) (lf 1499191)) (node (lf 696403) (lf 1004399483859370004) (lf 696403) (lf 696403)) (node (lf 141303419363537) (lf 8560226073697495678984) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7748434236364146507923) (lf 12482723875) (lf 8781695128555888640080) (lf 7748434236364146507923)) (node (lf 138001260109995) (lf 954863182198259758) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826971) (lf 950373881725190182) (lf 1826971) (lf 1826971)) (node (lf 16577781943) (lf 8781505941087655018510) (lf 16577781943) (lf 16577781943))) (node (node (lf 88859811084653856798556166) (lf 113262784528460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 954868679756578880) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 140752455090226) (lf 16443580645) (lf 16443580645)) (node (lf 141304224686273) (lf 1062946279820984368) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 61026184060971) (lf 12482871354) (lf 61026184060971) (lf 61026184060971)) (node (lf 15772246155) (lf 140746615840776) (lf 15772246155) (lf 15772246155)) (node (lf 16846250155) (lf 720652915320127496) (lf 16846250155) (lf 16846250155)) (node (lf 3309867) (lf 8560118002699601379364) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3244349) (lf 7674638259462424887334) (lf 1597573)) (node (lf 91277957943850287122137102) (lf 136352864600136) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12322920481182758518798) (lf 1004407179904008204) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1080994218402152620) (lf 936836692550746120) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13624270987) (lf 3244397) (lf 855785088431390776) (lf 13624270987)) (node (lf 135802505322675) (lf 954873077803057192) (lf 135802505322675) (lf 135802505322675)) (node (lf 729111) (lf 122607358967856) (lf 729111) (lf 729111)) (node (lf 8255348851) (lf 140748226920460) (lf 8255348851) (lf 8255348851))) (node (node (lf 221203) (lf 16912449603) (lf 221203) (lf 221203)) (node (lf 532543) (lf 1135020364117164078) (lf 532543) (lf 532543)) (node (lf 193520556802128) (lf 950373881993625642) (lf 193520556802128) (lf 193520556802128)) (node (lf 9445854497302812360888) (lf 8707691946493453205524) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 26940786647049) (lf 12885426216) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503794375) (lf 1008919572671742028) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 127558314950716) (lf 16577847527) (lf 16577847527)) (node (lf 3318163) (lf 134151156957244) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3375433) (lf 7010591503803715354666) (lf 2483134469)) (node (lf 131954281685164) (lf 138552693194836) (lf 131954281685164) (lf 131954281685164)) (node (lf 53331750412365) (lf 1004392886386851854) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957436268774) (lf 1153012773199069192) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 5301985295) (lf 3309941) (lf 936856480001851452) (lf 5301985295)) (node (lf 1405158271937331240) (lf 1135030259721961512) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 2023647) (lf 950352990869733412) (lf 2023647) (lf 2023647)) (node (lf 13724936103172250681444) (lf 1153055654421626892) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10738630796) (lf 109964249595950) (lf 10738630796) (lf 10738630796)) (node (lf 12819316918) (lf 9298113876334496874550) (lf 12819316918) (lf 12819316918)) (node (lf 942183) (lf 116010288382000) (lf 942183) (lf 942183)) (node (lf 16846315707) (lf 765703206855852070) (lf 16846315707) (lf 16846315707))) (node (node (lf 102815948431499) (lf 14228488276) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485861384) (lf 1004384089891045384) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487591464) (lf 950373883738456132) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3178773) (lf 1071971071261786192) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1006706695) (lf 3424597) (lf 855780690384879664) (lf 1006706695)) (node (lf 12013838485) (lf 102258474074152) (lf 12013838485) (lf 12013838485)) (node (lf 7583965257) (lf 1044957718626762766) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488510992464) (lf 1153022668803866632) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436219405) (lf 3383707) (lf 1153035866567475262) (lf 5436219405)) (node (lf 67624059232299) (lf 954873083708735560) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101272265) (lf 1004396186532397094) (lf 15101272265) (lf 15101272265)) (node (lf 16443547861) (lf 792711603769704462) (lf 16443547861) (lf 16443547861))) (node (node (lf 1351717) (lf 107215269232704) (lf 1351717) (lf 1351717)) (node (lf 141300197695665) (lf 9150512904345811009594) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 140752455073840) (lf 1876069) (lf 1876069)) (node (lf 140754468946156) (lf 855777398426681386) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 130304007577765) (lf 102266795671606) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443769540) (lf 1004407179635572744) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 1099005867393450088) (lf 7449976939) (lf 7449976939)) (node (lf 3309861) (lf 7010510435711887654948) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9195012228) (lf 3514795) (lf 1153035865627951152) (lf 9195012228)) (node (lf 31339772698647) (lf 864793387331960872) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728659) (lf 1004407180440879124) (lf 1728659) (lf 1728659)) (node (lf 132507057856721) (lf 1153035862943596552) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1243039678052057092) (lf 13422362659) (lf 1153052360450097232) (lf 1243039678052057092)) (node (lf 1126004372998013082) (lf 900822184887795758) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056395) (lf 1062965521677123622) (lf 2056395) (lf 2056395)) (node (lf 66528306077753) (lf 8781587005880947834894) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 100066766635142) (lf 136352529055820) (lf 100066766635142) (lf 100066766635142)) (node (lf 46734412128261) (lf 8265069192104676802624) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676933) (lf 950367285863284792) (lf 15906676933) (lf 15906676933)) (node (lf 141303956119745) (lf 97867272781874) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 34637904994319) (lf 131953878499386) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928820162629) (lf 1004384090159480844) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930661) (lf 720654014831771656) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178801) (lf 1044925280483246116) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90117) (lf 3277107) (lf 8560226089090658467876) (lf 90117)) (node (lf 61026049810471) (lf 113262583201856) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 950352989259120652) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148749317144652) (lf 1152999579059339272) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1138699) (lf 3260771) (lf 9003074054247129382960) (lf 1138699)) (node (lf 105015777091763) (lf 1080966172666970152) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762089264516544363790356) (lf 1044957719029415956) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419314385) (lf 720654015100207116) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220741) (lf 1597516) (lf 1153052362060709992) (lf 1220741)) (node (lf 1423205656265465914) (lf 1135009369000722478) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6510321741) (lf 140752454991910) (lf 6510321741) (lf 6510321741)) (node (lf 13872496542763149099064) (lf 9003083042754686468110) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 26940786663461) (lf 1135023667417153620) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111478853765) (lf 8855446067257749012544) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 1062965522885083192) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1157563658807279808) (lf 101165807665208) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1204363) (lf 3440961) (lf 8781478932684030279718) (lf 1204363)) (node (lf 4362477615) (lf 16107044940) (lf 4362477615) (lf 4362477615)) (node (lf 131405532717255) (lf 1044951121422778380) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211051) (lf 140748226887688) (lf 7584211051) (lf 7584211051))) (node (node (lf 5167489035) (lf 3285391) (lf 8707718987882426777656) (lf 5167489035)) (node (lf 7010591510958326464662) (lf 131948912148520) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974871) (lf 14966587452) (lf 974871) (lf 974871)) (node (lf 16846332147) (lf 1153018271025725452) (lf 16846332147) (lf 16846332147))) (node (node (lf 1532059) (lf 136352529055784) (lf 1532059) (lf 1532059)) (node (lf 516155) (lf 1135030259721961518) (lf 516155) (lf 516155)) (node (lf 141302345375905) (lf 1062972119015325738) (lf 141302345375905) (lf 141302345375905)) (node (lf 2056315) (lf 792723705108496420) (lf 2056315) (lf 2056315))) (node (node (lf 31339370061833) (lf 15033172008) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120453701) (lf 1135039055815114828) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 17180549180) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 1062953976402378814) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3391821) (lf 8707908131370195288106) (lf 9463472261)) (node (lf 11289920813158002606098) (lf 138554572243056) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62128917192783) (lf 1004399483456716814) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 7231916385199915925512) (lf 1974385) (lf 1974385))) (node (node (lf 13825597578) (lf 3424633) (lf 1062977062656868412) (lf 13825597578)) (node (lf 12953526455) (lf 11543347246) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002143725928598) (lf 950360687451242532) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712114419) (lf 855771899660582926) (lf 16712114419) (lf 16712114419))) (node (node (lf 1288063580033433614) (lf 138551552344110) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 35738222010417) (lf 7822284280641524072506) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990885) (lf 936845485086998576) (lf 1990885) (lf 1990885)) (node (lf 68727732084797) (lf 855775199403425830) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1053944578930204834) (lf 12214255662) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128106595147913) (lf 1004393985495842824) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803301) (lf 1099000917779185732) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326229) (lf 1099005863165591656) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 8560145030894435418160) (lf 11208302727)) (node (lf 16443187349) (lf 123151745138728) (lf 16443187349) (lf 16443187349)) (node (lf 132506252353737) (lf 140751649488910) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107241) (lf 7231979435594699227144) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1225023082331209736) (lf 3539327) (lf 1153055657777070142) (lf 1225023082331209736)) (node (lf 94905178124558541550600218) (lf 1008922876307046484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761883) (lf 950360687585460262) (lf 761883) (lf 761883)) (node (lf 974963) (lf 828740400788733966) (lf 974963) (lf 974963))) (node (node (lf 11611185285) (lf 1135014321366990912) (lf 11611185285) (lf 11611185285)) (node (lf 1153027620231119008) (lf 8855446063959214129210) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852630117) (lf 1004410480989077554) (lf 7852630117) (lf 7852630117)) (node (lf 210014909087806) (lf 801737501433020464) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 8707655931444491223180) (lf 116560447045686) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262142083443753096) (lf 1044951121154342920) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 1099008065611399276) (lf 16040960235) (lf 16040960235)) (node (lf 3309863) (lf 1153012775078117412) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3178809) (lf 1153049058962374692) (lf 155659)) (node (lf 34637770711055) (lf 136352327729216) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947084) (lf 950357387305697292) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873069) (lf 765699906710355976) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2885902347) (lf 3211625) (lf 7010591508201761865778) (lf 2885902347)) (node (lf 105015777091751) (lf 105558217064488) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098997070630109380) (lf 140752454844436) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445818464107210014928) (lf 1152999579327774732) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1237015) (lf 13826023502) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1117002666804314158) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 950360687853895722) (lf 8389369933) (lf 8389369933)) (node (lf 136905775456441) (lf 792721505279934484) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 31339370061863) (lf 1117024662070427760) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670170696942895236) (lf 1117002666804346952) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 1098994319904112696) (lf 7047274567) (lf 7047274567)) (node (lf 3187075) (lf 1044936279357980728) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 1153025969352065062) (lf 7158066364012550996100)) (node (lf 62126769446953) (lf 123159127523406) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092566125297862) (lf 1071979316256817164) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856700463) (lf 7674584199774221926408) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 11610988677) (lf 3457393) (lf 8781587028970692018232) (lf 11610988677)) (node (lf 9076653869361651826838) (lf 1080977167783411752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777863) (lf 127558315409512) (lf 1777863) (lf 1777863)) (node (lf 9224480056519836713138) (lf 140746884087820) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805797005) (lf 11544059980) (lf 10805797005) (lf 10805797005)) (node (lf 516143) (lf 9150422830154240180278) (lf 516143) (lf 516143)) (node (lf 1153045214564843680) (lf 1099000916034355242) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1007723) (lf 882795697656070180) (lf 1007723) (lf 1007723))) (node (node (lf 89464347790445215167578120) (lf 1409070) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 44535120437257) (lf 9298276022413756923988) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 950373883335802942) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244301) (lf 936856485370658884) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3408207) (lf 7674647272159237783600) (lf 10000375941)) (node (lf 16308953267) (lf 105564659515432) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418185) (lf 116008006680590) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 7010564463514253410312) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288457229) (lf 3219847) (lf 140753863868476) (lf 3288457229)) (node (lf 136352328261814) (lf 1135007173199233078) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120901717) (lf 1044951123033391140) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028069) (lf 1062937482520002574) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 319523) (lf 107214866579514) (lf 319523) (lf 319523)) (node (lf 106115691389105) (lf 7822320309438543102010) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990887) (lf 1044957720908464176) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675216444) (lf 1062940782262845478) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 97318390292645) (lf 622638) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906181) (lf 1004399483054063624) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063176) (lf 1071979320820219984) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473695) (lf 140753327358060) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 7674728336952530599984) (lf 13355835527)) (node (lf 134152768077972) (lf 864791188308672552) (lf 134152768077972) (lf 134152768077972)) (node (lf 1080987069898670280) (lf 950352989795991572) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419363561) (lf 7674728314962298044424) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3422740499) (lf 376867) (lf 1153051260133146692) (lf 3422740499)) (node (lf 105015911211163) (lf 837769590141796398) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388744587329562) (lf 1004407181648838694) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 16712130791) (lf 1071934784022216718) (lf 16712130791) (lf 16712130791))) (node (node (lf 30239724216359) (lf 1008916280780783688) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 9298276008120105762874) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1062965522482430002) (lf 7852564517) (lf 7852564517)) (node (lf 141304224751841) (lf 882802294725836848) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 26941189349415) (lf 138550679928886) (lf 26941189349415) (lf 26941189349415)) (node (lf 5167996939) (lf 1071979315988381704) (lf 5167996939) (lf 5167996939)) (node (lf 16846282987) (lf 140753462091886) (lf 16846282987) (lf 16846282987)) (node (lf 3195179) (lf 7674638258362913259556) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 6789194543922755797030) (lf 1138821)) (node (lf 91276186993368266130636814) (lf 116561655005256) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12322920481182758551622) (lf 116007872462860) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 139104396091565) (lf 87970057519112) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11476770955) (lf 3342697) (lf 1153025970157371442) (lf 11476770955)) (node (lf 135802102669479) (lf 1116998268757737512) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098995421161226388) (lf 116009886548010) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445818464106941382832) (lf 855771899526365196) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282159251) (lf 16107724912) (lf 12282159251) (lf 12282159251)) (node (lf 4362592311) (lf 1008919572671741998) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401323098192) (lf 1004407181917274154) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303956185273) (lf 1098966279941685268) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 57728185999399) (lf 376872) (lf 57728185999399) (lf 57728185999399)) (node (lf 6912811079) (lf 8855446071655795523656) (lf 6912811079) (lf 6912811079)) (node (lf 16577798375) (lf 122608700391484) (lf 16577798375) (lf 16577798375)) (node (lf 3260675) (lf 107762877497404) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 7674638261661448142890) (lf 2483101701)) (node (lf 132504104607917) (lf 123159530176596) (lf 132504104607917) (lf 132504104607917)) (node (lf 8781650092016033906830) (lf 140752454778892) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192090831) (lf 6789149491433807593480) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 122887) (lf 3195253) (lf 1153052358839484472) (lf 122887)) (node (lf 66524816023607) (lf 1135023662652096552) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023635) (lf 17181597856) (lf 2023635) (lf 2023635)) (node (lf 68727597867109) (lf 1153049057351761932) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10738679956) (lf 107214597963822) (lf 10738679956) (lf 10738679956)) (node (lf 105565935583414) (lf 1116992771199696950) (lf 105565935583414) (lf 105565935583414)) (node (lf 942181) (lf 1004400585250062384) (lf 942181) (lf 942181)) (node (lf 16980599027) (lf 1071946882005975076) (lf 16980599027) (lf 16980599027))) (node (node (lf 10994736874783047434250) (lf 13423181896) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99135754527527676485877828) (lf 1004379691844468744) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820840) (lf 1071979319612260414) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408145) (lf 140750643003460) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221666949) (lf 3539279) (lf 8707691961886615994416) (lf 13221666949)) (node (lf 12416606373) (lf 136350985551912) (lf 12416606373) (lf 12416606373)) (node (lf 7583965261) (lf 1004410478573158414) (lf 7583965261) (lf 7583965261)) (node (lf 62129722695729) (lf 7010591485112017682440) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5436219407) (lf 3441021) (lf 8560226103384309628990) (lf 5436219407)) (node (lf 33539064487979) (lf 1116994973712973882) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272277) (lf 140751649669156) (lf 15101272277) (lf 15101272277)) (node (lf 16712114389) (lf 1153011674090078222) (lf 16712114389) (lf 16712114389))) (node (node (lf 1368227) (lf 1116999922454822970) (lf 1368227) (lf 1368227)) (node (lf 141300197744817) (lf 1008908577555447866) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925283) (lf 1098994319367241776) (lf 1925283) (lf 1925283)) (node (lf 141304224719085) (lf 792727003643379754) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 130303739125925) (lf 16107044910) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013001) (lf 1004403881100640264) (lf 119311039013001) (lf 119311039013001)) (node (lf 1117024664621465800) (lf 1062977070374420584) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3195173) (lf 6494001601647080685604) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3440993) (lf 8707800048277673082928) (lf 1122313)) (node (lf 34638441930803) (lf 1080963973643681832) (lf 34638441930803) (lf 34638441930803)) (node (lf 1745107) (lf 950357387842568212) (lf 1745107) (lf 1745107)) (node (lf 141303419363505) (lf 8707800026287440527368) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1220629) (lf 12482797626) (lf 1153049061915164752) (lf 1220629)) (node (lf 855786745484361882) (lf 1116992771199516718) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728715) (lf 1004417077253636134) (lf 1728715) (lf 1728715)) (node (lf 1117028513516142774) (lf 1153025967741452302) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 88859811120682653817520134) (lf 123156241842252) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 1008911876090331200) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 116010825252920) (lf 15638241477) (lf 15638241477)) (node (lf 141304224555201) (lf 1071953479075741744) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 34637904994343) (lf 113262180548666) (lf 34637904994343) (lf 34637904994343)) (node (lf 1053955576127045770) (lf 140751649439752) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15772246187) (lf 6493884492663606050824) (lf 15772246187) (lf 15772246187)) (node (lf 3326251) (lf 8707691955289546227748) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138823) (lf 3277117) (lf 8560081975002093977638) (lf 1138823)) (node (lf 1450033) (lf 138551887888456) (lf 1450033) (lf 1450033)) (node (lf 12322920480632667160590) (lf 950367282910494732) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1135039063399415980) (lf 1044923083607834632) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 11476885643) (lf 3260781) (lf 936849882932019256) (lf 11476885643)) (node (lf 100617327796375) (lf 1008916274136809512) (lf 100617327796375) (lf 100617327796375)) (node (lf 680007) (lf 122607493185586) (lf 680007) (lf 680007)) (node (lf 7852679219) (lf 1153011673955860492) (lf 7852679219) (lf 7852679219))) (node (node (lf 221195) (lf 16913031292) (lf 221195) (lf 221195)) (node (lf 4228341815) (lf 1008922871206674478) (lf 4228341815) (lf 4228341815)) (node (lf 193520556769360) (lf 1004417077522071594) (lf 193520556769360) (lf 193520556769360)) (node (lf 9445854497302812229816) (lf 140747420958740) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 57727649128485) (lf 13422362664) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512007) (lf 1080977167783411788) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 129756532932668) (lf 16040911015) (lf 16040911015)) (node (lf 3326211) (lf 17181179964) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3408201) (lf 8707691958588081111082) (lf 4630618117)) (node (lf 16107700401) (lf 131956428636256) (lf 16107700401) (lf 16107700401)) (node (lf 62127843434573) (lf 1004393985898496014) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080995317913796814) (lf 7010528434717234380808) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5301985295) (lf 3342709) (lf 1044942872669356092) (lf 5301985295)) (node (lf 11511308769138242404392) (lf 1135039055815114792) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1826967) (lf 1004396186398179364) (lf 1826967) (lf 1826967)) (node (lf 13724918087124272316500) (lf 738678309348737038) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 157231907782670) (lf 13086851118) (lf 157231907782670) (lf 157231907782670)) (node (lf 1581121) (lf 9150593966940080570422) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 122607358148656) (lf 942187) (lf 942187)) (node (lf 16846250171) (lf 792724804620124198) (lf 16846250171) (lf 16846250171))) (node (node (lf 129205167038635) (lf 15033794656) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614661) (lf 122606285029384) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205353373736) (lf 1044951125180874820) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3195157) (lf 1098992669026058320) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617319431) (lf 3473749) (lf 936845484885508144) (lf 2617319431)) (node (lf 16443138213) (lf 105557411610664) (lf 16443138213) (lf 16443138213)) (node (lf 7584096337) (lf 1062965520066510862) (lf 7584096337) (lf 7584096337)) (node (lf 111225344864161882050265136) (lf 882780298319200264) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5436219401) (lf 3408255) (lf 8707908142365311565886) (lf 5436219401)) (node (lf 34638576115755) (lf 113261241024588) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711950553) (lf 950356289538883622) (lf 16711950553) (lf 16711950553)) (node (lf 9298276040563618513108) (lf 7010555459613533536270) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1315073083908046852) (lf 954870336271843392) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 141300197695649) (lf 9298086856935755857978) (lf 141300197695649) (lf 141300197695649)) (node (lf 7315726437) (lf 950360688390766642) (lf 7315726437) (lf 7315726437)) (node (lf 139105000128748) (lf 936842191719497770) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 130304007577741) (lf 105565330604086) (lf 130304007577741) (lf 130304007577741)) (node (lf 7969930299079227113608) (lf 950367282642059272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742763) (lf 140753059340392) (lf 7315742763) (lf 7315742763)) (node (lf 3326245) (lf 7674593222366639472676) (lf 3326245) (lf 3326245)))) (node (node (node (lf 109960357789828) (lf 3539297) (lf 8707908134668730171440) (lf 109960357789828)) (node (lf 65424767508519) (lf 900822184887795752) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 1004410478975811604) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 8707908112678497615880) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1243039678052057092) (lf 13423108168) (lf 1153055658985029712) (lf 1243039678052057092)) (node (lf 1126002723126591642) (lf 927843783054671918) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1663131) (lf 1062972118746890278) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466164312) (lf 1153035863346249742) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 126456052375714) (lf 138551552344140) (lf 126456052375714) (lf 126456052375714)) (node (lf 97926681079912863791333380) (lf 9298086860234290741312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 950373882933149752) (lf 15906676901) (lf 15906676901)) (node (lf 141303419248833) (lf 855781796473192498) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 61027123601455) (lf 136351925076026) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535388872717) (lf 122606285062156) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 6493893499862860808200) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211569) (lf 140748494700580) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 8707800041680603316260) (lf 155653)) (node (lf 34637770743823) (lf 116561118134336) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114947140) (lf 1004396184787566604) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845590604) (lf 7674512142180183867400) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1006739467) (lf 3309923) (lf 1153051258790969392) (lf 1006739467)) (node (lf 101717107957927) (lf 1116994970222805032) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 1062965520469164052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419314353) (lf 6493893502061884063756) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14295408773) (lf 13825064995) (lf 1153055660595642472) (lf 14295408773)) (node (lf 1423205656265465914) (lf 927847081589604398) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 8389402717) (lf 950356289807319082) (lf 8389402717) (lf 8389402717)) (node (lf 136905775554793) (lf 1153052356020912142) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31338833174565) (lf 1080987068958376032) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026937276696404162) (lf 927851479636213832) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892455) (lf 1062972119954849848) (lf 1892455) (lf 1892455)) (node (lf 1157561459784024256) (lf 855785095008075832) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1335435) (lf 3506497) (lf 1044926379994873894) (lf 1335435)) (node (lf 62126769446959) (lf 16643981388) (lf 62126769446959) (lf 62126769446959)) (node (lf 113813078204559) (lf 1044957718492545036) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211047) (lf 6125057697579801018376) (lf 7584211047) (lf 7584211047))) (node (node (lf 5167489029) (lf 3342703) (lf 8707746009480191049784) (lf 5167489029)) (node (lf 9076653869361651925158) (lf 136347495530536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419557378146326) (lf 122608298491966) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16443662515) (lf 828739301277106188) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550627475) (lf 138549404860456) (lf 12550627475) (lf 12550627475)) (node (lf 4228309039) (lf 1117024657037197358) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564909264) (lf 1071972721200316458) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 1024123) (lf 801730904363253796) (lf 1024123) (lf 1024123))) (node (node (lf 57728186064937) (lf 16107044904) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259987013) (lf 8265096221399022469198) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642343) (lf 17181597756) (lf 66528037642343) (lf 66528037642343)) (node (lf 3383707) (lf 1071961175657136190) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 1153049059365027882) (lf 10000343173)) (node (lf 11289920815357025861650) (lf 138555109113976) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510223439) (lf 950357387439915022) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946281) (lf 7674638242969750470664) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13825597574) (lf 3449251) (lf 140753058463804) (lf 13825597574)) (node (lf 16711622839) (lf 113261241024558) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 1004403882979688484) (lf 1777753) (lf 1777753)) (node (lf 139104664576213) (lf 882793497424855054) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15101075617) (lf 954870335600754742) (lf 15101075617) (lf 15101075617)) (node (lf 1441187619047702584) (lf 8855301948771138011194) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 950373882396278832) (lf 1876163) (lf 1876163)) (node (lf 68727329366077) (lf 882796797167697958) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1053936882281627786) (lf 12482723886) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119311039013061) (lf 950352988990685192) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789388489) (lf 1044957723055947856) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359007) (lf 140753058922600) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 8707718983484380266544) (lf 13355786375)) (node (lf 16443023509) (lf 131948911902760) (lf 16443023509) (lf 16443023509)) (node (lf 123159329751240) (lf 140752454795278) (lf 123159329751240) (lf 123159329751240)) (node (lf 141303419363565) (lf 7674701293364533772296) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1204243) (lf 1335336) (lf 8560226106682844512324) (lf 1204243)) (node (lf 105015911276715) (lf 1117009267364134996) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007691) (lf 1004403883113906214) (lf 1007691) (lf 1007691)) (node (lf 974951) (lf 7674674275065304383502) (lf 974951) (lf 974951))) (node (node (lf 15369347237) (lf 109956263641123) (lf 15369347237) (lf 15369347237)) (node (lf 1153027620231053472) (lf 9150593969139103825978) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7315693637) (lf 950373882530496562) (lf 7315693637) (lf 7315693637)) (node (lf 210014640652350) (lf 828759099197292592) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1062946280693907596) (lf 123157516910646) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1663051) (lf 1044957718224109576) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 1099008066416705644) (lf 16846266603) (lf 16846266603)) (node (lf 3326247) (lf 6789194542823244169252) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548875) (lf 3211577) (lf 8781713118765142343716) (lf 548875)) (node (lf 61027123585063) (lf 138551351017536) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114897932) (lf 1004400582834143244) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639725) (lf 792721504474628104) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5033517067) (lf 3228009) (lf 8707691962986127622194) (lf 5033517067)) (node (lf 105015777091735) (lf 927847081589604392) (lf 105015777091735) (lf 105015777091735)) (node (lf 972894631594852500) (lf 122606553661476) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445818464107210014896) (lf 747685508469276684) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 188435) (lf 14228676692) (lf 188435) (lf 188435)) (node (lf 4362592315) (lf 1135017065582231598) (lf 4362592315) (lf 4362592315)) (node (lf 1843423) (lf 1004403883382341674) (lf 1843423) (lf 1843423)) (node (lf 141303956283625) (lf 855771900063236116) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 26940786663433) (lf 1135039060579942512) (lf 26940786663433) (lf 26940786663433)) (node (lf 1026937276495052932) (lf 8265069196502723313736) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 140752455139384) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 1062950677867495480) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3195205) (lf 8560226090190170095654) (lf 1089541)) (node (lf 7583703081) (lf 131955220676686) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 1098994316951322636) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449960495) (lf 8560027915313891016712) (lf 7449960495) (lf 7449960495))) (node (node (lf 94567463469188) (lf 3482023) (lf 8707908139066776682552) (lf 94567463469188)) (node (lf 9076653868811560468630) (lf 1135020364117164072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023641) (lf 129757338665068) (lf 2023641) (lf 2023641)) (node (lf 2007157) (lf 1153025967607234572) (lf 2007157) (lf 2007157))) (node (node (lf 10403094669) (lf 13087637580) (lf 10403094669) (lf 10403094669)) (node (lf 106115691405495) (lf 9297996782744185028662) (lf 106115691405495) (lf 106115691405495)) (node (lf 9445746397715736690848) (lf 140751649718314) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 1007675) (lf 936838893184614436) (lf 1007675) (lf 1007675))) (node (node (lf 1400875) (lf 12215222326) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 9150666047623862812768) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129453998121) (lf 1004417078864248894) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293453) (lf 1044942876427747396) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3440975) (lf 7010591507102250238000) (lf 11074117765)) (node (lf 16308986035) (lf 11543347240) (lf 16308986035) (lf 16308986035)) (node (lf 5436448841) (lf 122605076447246) (lf 5436448841) (lf 5436448841)) (node (lf 62129856913457) (lf 7231925392399170682888) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5435940877) (lf 3375485) (lf 7674728344649111994430) (lf 5435940877)) (node (lf 1531963) (lf 864793394579767354) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 1044957720103157796) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028053) (lf 1071944681774759950) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 352291) (lf 954870335869190202) (lf 352291) (lf 352291)) (node (lf 106115691389089) (lf 8855337977568157040698) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892547) (lf 1062965522348212272) (lf 1892547) (lf 1892547)) (node (lf 14020088513050138345532) (lf 1071947981517602854) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 97318390292621) (lf 13825065006) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502109321) (lf 950357387037261832) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664621465828) (lf 1098994321514725456) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490079) (lf 1099009161700474990) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 8560172052492199690288) (lf 11208417415)) (node (lf 134152365310100) (lf 927841584031383592) (lf 134152365310100) (lf 134152365310100)) (node (lf 131956429430984) (lf 1004396185324437524) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192074449) (lf 8560172030501967134728) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422773267) (lf 1597486) (lf 1153055658179723332) (lf 3422773267)) (node (lf 138001528610987) (lf 864791188308672558) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827019) (lf 950367284655325222) (lf 1827019) (lf 1827019)) (node (lf 16712130743) (lf 140747018305550) (lf 16712130743) (lf 16712130743))) (node (node (lf 88858040197222780681601030) (lf 1117002671837872200) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1614019) (lf 9298059838636526469184) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1071979318806954034) (lf 6778560549) (lf 6778560549)) (node (lf 141304224751809) (lf 936845490254381104) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 34637904994347) (lf 105565599039546) (lf 34637904994347) (lf 34637904994347)) (node (lf 15772278987) (lf 1098994316682887176) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 140753864745076) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 8560081973902582349860) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 792724797909237798) (lf 1204357)) (node (lf 91277957943850287122169894) (lf 123158724870216) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322785372643846045710) (lf 122604942229516) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 139104127590573) (lf 855771899257929736) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624254603) (lf 3178861) (lf 8707908135768241799218) (lf 13624254603)) (node (lf 105015642841255) (lf 1135012667535654952) (lf 105015642841255) (lf 105015642841255)) (node (lf 729159) (lf 122606956314666) (lf 729159) (lf 729159)) (node (lf 9445818463007429755056) (lf 936836692819181580) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12282159239) (lf 16644595832) (lf 12282159239) (lf 12282159239)) (node (lf 4362592303) (lf 1080977167783411758) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401323098192) (lf 950367284923760682) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 136904835801273) (lf 7674638249566820237332) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 57727112241161) (lf 12214255656) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217785703672605851654) (lf 9298239987019668127816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 116012436029500) (lf 15638257863) (lf 15638257863)) (node (lf 3285391) (lf 114359947362364) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 1153018273038991402) (lf 4630585349)) (node (lf 12886352044) (lf 131955623329876) (lf 12886352044) (lf 12886352044)) (node (lf 1712209) (lf 950340894765252622) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 7674593206973476683784) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 385039) (lf 3228021) (lf 1062953972912341052) (lf 385039)) (node (lf 66524279136297) (lf 1080987063388209192) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728663) (lf 17181696160) (lf 1728663) (lf 1728663)) (node (lf 68727597867093) (lf 1153051256375050252) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10738679948) (lf 107214866432046) (lf 10738679948) (lf 10738679948)) (node (lf 12886466746) (lf 1135007169977614390) (lf 12886466746) (lf 12886466746)) (node (lf 827427) (lf 950360688256548912) (lf 827427) (lf 827427)) (node (lf 16980599019) (lf 1098968479770247204) (lf 16980599019) (lf 16980599019))) (node (node (lf 10994736881380117200906) (lf 1409100) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135164195684672269221896) (lf 1004380791356112904) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807456308923179341512744) (lf 1099000917376532542) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457297) (lf 1044949473497514064) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 8781478938181588418608) (lf 13221798021)) (node (lf 12416606357) (lf 138550008840232) (lf 12416606357) (lf 12416606357)) (node (lf 62128917192777) (lf 1004417075643023374) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722499121) (lf 7674674271766769500168) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3288440841) (lf 3506557) (lf 8707800055974254477374) (lf 3288440841)) (node (lf 67624059232307) (lf 1080969475228827712) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564368585) (lf 140752454975524) (lf 14564368585) (lf 14564368585)) (node (lf 16980549861) (lf 7010528438015769264142) (lf 16980549861) (lf 16980549861))) (node (node (lf 1400995) (lf 1135014320964337722) (lf 1400995) (lf 1400995)) (node (lf 141300197744801) (lf 1080966172667117626) (lf 141300197744801) (lf 141300197744801)) (node (lf 1990851) (lf 1099000916437008432) (lf 1990851) (lf 1990851)) (node (lf 1153060609606975724) (lf 801734202898137130) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 130303739125901) (lf 16643981358) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 116007604027400) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117024664621449416) (lf 1071984269629177960) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3227941) (lf 6789149506826970382372) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4899282953) (lf 3473761) (lf 8781587024572645507120) (lf 4899282953)) (node (lf 31339772796967) (lf 1116992771199516712) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728707) (lf 950360686377500692) (lf 1728707) (lf 1728707)) (node (lf 132507191877809) (lf 8781587002582412951560) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 151734014066692) (lf 12886237248) (lf 8781713142954398154832) (lf 151734014066692)) (node (lf 1126004372998078634) (lf 1135007169977434158) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056403) (lf 1044951123167608870) (lf 2056403) (lf 2056403)) (node (lf 2039929) (lf 7674728318260832927758) (lf 2039929) (lf 2039929))) (node (node (lf 88859811120685952352403462) (lf 123158389325900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 1116998268757835840) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 122607895019576) (lf 15638241445) (lf 15638241445)) (node (lf 141303956250849) (lf 1098975076840013872) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 26941189316623) (lf 116560715481146) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710789) (lf 140752454746120) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 7674476113383164837896) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359023) (lf 8781478931584518651940) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1153018272770555942) (lf 1204359)) (node (lf 35737416622121) (lf 13825065036) (lf 35737416622121) (lf 35737416622121)) (node (lf 131405666967755) (lf 1004410478438940684) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135037413930598572) (lf 1062937482117349384) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13624500363) (lf 3309933) (lf 1062950674377441336) (lf 13624500363)) (node (lf 135801968418983) (lf 1117002666804314152) (lf 135801968418983) (lf 135801968418983)) (node (lf 679959) (lf 122607895838776) (lf 679959) (lf 679959)) (node (lf 7986896947) (lf 1153012773467504652) (lf 7986896947) (lf 7986896947))) (node (node (lf 483355) (lf 102265520603176) (lf 483355) (lf 483355)) (node (lf 4228341815) (lf 1080980466318344238) (lf 4228341815) (lf 4228341815)) (node (lf 141302345441489) (lf 1044951123436044330) (lf 141302345441489) (lf 141302345441489)) (node (lf 9187586568371679461560) (lf 1153051256911921172) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 31338833158153) (lf 622632) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503843527) (lf 1080987063388209228) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 130856044576828) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 882809991307231294) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 140748897353770) (lf 2483200005)) (node (lf 1466419) (lf 136354475212896) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 950352989393338382) (lf 5436465229) (lf 5436465229)) (node (lf 131957436268750) (lf 7674611221371986198536) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 9597698182) (lf 3252619) (lf 140750642249788) (lf 9597698182)) (node (lf 1405189058732695606) (lf 1135043453861691432) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 2023623) (lf 950356289404665892) (lf 2023623) (lf 2023623)) (node (lf 13724936101522781798484) (lf 792721504877281294) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 157234323734550) (lf 131954482479150) (lf 157234323734550) (lf 157234323734550)) (node (lf 35738356260921) (lf 9298167919530025418806) (lf 35738356260921) (lf 35738356260921)) (node (lf 106994141370981130044981282) (lf 1004407182319927344) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1135045111048913082) (lf 801732003874881574) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 129204227498123) (lf 16107536496) (lf 129204227498123) (lf 129204227498123)) (node (lf 128106595147973) (lf 950349690455752712) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803303) (lf 1062965523690389572) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227925) (lf 140751448309840) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2617368583) (lf 3490133) (lf 1044931877553012784) (lf 2617368583)) (node (lf 16443138197) (lf 109955994992680) (lf 16443138197) (lf 16443138197)) (node (lf 123709085573321) (lf 1062972117136277518) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510795824) (lf 936823494652952584) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1225005487863463944) (lf 3441023) (lf 8781713133058793504830) (lf 1225005487863463944)) (node (lf 34638576050203) (lf 116559775957068) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885001) (lf 1004399485067329574) (lf 16711885001) (lf 16711885001)) (node (lf 2023543) (lf 7674638246268285353998) (lf 2023543) (lf 2023543))) (node (node (lf 1315106069458231330) (lf 1008913531800387648) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 141300197630113) (lf 8855392020763685584954) (lf 141300197630113) (lf 141300197630113)) (node (lf 7852597349) (lf 1004403883919212594) (lf 7852597349) (lf 7852597349)) (node (lf 140754468897004) (lf 1044928582776586282) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 130303739076749) (lf 109963377180726) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560226109437932765320) (lf 936823494854443016) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960491) (lf 140753059438696) (lf 7449960491) (lf 7449960491)) (node (lf 3162407) (lf 8560036937906308562980) (lf 3162407) (lf 3162407)))) (node (node (node (lf 109960357789828) (lf 3162467) (lf 8781695110963702595632) (lf 109960357789828)) (node (lf 34638307680295) (lf 927843783054671912) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327672045637) (lf 950373880517230612) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419347153) (lf 1153049057083326472) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 151738241949700) (lf 13422362691) (lf 8781713156148537688168) (lf 151738241949700)) (node (lf 68723839311931) (lf 954865381221548078) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056347) (lf 1071979318001647654) (lf 2056347) (lf 2056347)) (node (lf 13872496543863466164280) (lf 1153049057485979662) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 126455045701766) (lf 1008922877850550356) (lf 126455045701766) (lf 126455045701766)) (node (lf 97926681115941660810297348) (lf 8855392024062220468288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 1004417078461595704) (lf 16443547845) (lf 16443547845)) (node (lf 1157563659344281824) (lf 936846589766008882) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 61026184060943) (lf 138550948364346) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 1004392886252634124) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429645) (lf 639585917903945736) (lf 68726792429645) (lf 68726792429645)) (node (lf 3244337) (lf 8560145024297365651492) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 8781587017975575740452) (lf 90119)) (node (lf 61027123585067) (lf 123158187999296) (lf 61027123585067) (lf 61027123585067)) (node (lf 100344237589254090412032012) (lf 950356287794053132) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788193594314358860) (lf 738678308946083848) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 2885787659) (lf 3342691) (lf 1153052358302613552) (lf 2885787659)) (node (lf 101717107957911) (lf 1135009369000722472) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771141) (lf 1062972117538930708) (lf 134704738771141) (lf 134704738771141)) (node (lf 132506789224625) (lf 6789041407241773760524) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1745045) (lf 13825761358) (lf 1153052362329145452) (lf 1745045)) (node (lf 173731159187514) (lf 1008911876090232878) (lf 173731159187514) (lf 173731159187514)) (node (lf 6241820749) (lf 1004399485335765034) (lf 6241820749) (lf 6241820749)) (node (lf 141303956300009) (lf 1153055654555844622) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 22542605918217) (lf 1117015865977405536) (lf 22542605918217) (lf 22542605918217)) (node (lf 954873085387358340) (lf 1008916274136842312) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449944167) (lf 1071972722139840568) (lf 7449944167) (lf 7449944167)) (node (lf 9482761497348356702400) (lf 882806692772347960) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1597579) (lf 3522881) (lf 140748628918310) (lf 1597579)) (node (lf 7583703087) (lf 16912449612) (lf 7583703087) (lf 7583703087)) (node (lf 131405532717199) (lf 1062965519932293132) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211023) (lf 6493992579054663139336) (lf 7584211023) (lf 7584211023))) (node (node (lf 1207006482449645572) (lf 3375473) (lf 8560226100085774745656) (lf 1207006482449645572)) (node (lf 9076653869361651925142) (lf 138546787221544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777875) (lf 116012436684880) (lf 1777875) (lf 1777875)) (node (lf 16577880243) (lf 7010591487311040937996) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550627467) (lf 102266124582947) (lf 12550627467) (lf 12550627467)) (node (lf 4228309039) (lf 7084387493895012302902) (lf 4228309039) (lf 4228309039)) (node (lf 1013431976446263456) (lf 1071979318270083114) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 8389615675) (lf 828752502127525924) (lf 8389615675) (lf 8389615675))) (node (node (lf 57727649128457) (lf 16643981352) (lf 57727649128457) (lf 57727649128457)) (node (lf 40136939708425) (lf 9298167932724164952142) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642341) (lf 17181696060) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293449) (lf 1098982773421408318) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 1153055656434892842) (lf 11074084997)) (node (lf 12550856883) (lf 11543101480) (lf 12550856883) (lf 12550856883)) (node (lf 7583965263) (lf 950360685974847502) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946257) (lf 8560081958509419560968) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 113259295359110) (lf 3506553) (lf 140753326932028) (lf 113259295359110)) (node (lf 136902151184567) (lf 100067101474870) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288981) (lf 122606552842276) (lf 6510288981) (lf 6510288981)) (node (lf 16980549875) (lf 936836692953399310) (lf 16980549875) (lf 16980549875))) (node (node (lf 15033958561) (lf 878307492936286266) (lf 15033958561) (lf 15033958561)) (node (lf 1441187619047702576) (lf 9150449853951027707962) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876131) (lf 1004417077924724784) (lf 1876131) (lf 1876131)) (node (lf 68727329235005) (lf 936839992696242214) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8633913990596238000266) (lf 12885426222) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035269) (lf 1004396184519131144) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 1062965524495695952) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408159) (lf 1071986464424575084) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 8781505959779352690736) (lf 10134610055)) (node (lf 101167016476820) (lf 138546786975784) (lf 101167016476820) (lf 101167016476820)) (node (lf 131955422773448) (lf 950350790772703252) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507192107217) (lf 8560145008904202862600) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1543675923) (lf 1597480) (lf 1153035866970128452) (lf 1543675923)) (node (lf 105015911276699) (lf 1135023665873649748) (lf 105015911276699) (lf 105015911276699)) (node (lf 614427) (lf 116009617293350) (lf 614427) (lf 614427)) (node (lf 974903) (lf 1153022669206519822) (lf 974903) (lf 974903))) (node (node (lf 1026915284114751620) (lf 109964249628744) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1153027619828400288) (lf 9298167921729048674362) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7315693605) (lf 1044951123972915250) (lf 7315693605) (lf 7315693605)) (node (lf 1720442135784570942) (lf 96767761154096) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 1062944631225090188) (lf 131953610063926) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302231115) (lf 1062965519663857672) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 140753327775852) (lf 15906726091) (lf 15906726091)) (node (lf 3424553) (lf 792723698397610020) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227961) (lf 1153051257985663012) (lf 77978150488493595035746308)) (node (lf 61026049777679) (lf 13422395464) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 950360685840629772) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 801728703729385480) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9597722763) (lf 3260777) (lf 140749434224690) (lf 9597722763)) (node (lf 135802505339063) (lf 954868679756480552) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098997070630109332) (lf 116009618112550) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8892402629997261095088) (lf 792721504743063564) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 188423) (lf 15033983072) (lf 188423) (lf 188423)) (node (lf 4362592315) (lf 123151745384494) (lf 4362592315) (lf 4362592315)) (node (lf 1827023) (lf 116009885728810) (lf 1827023) (lf 1827023)) (node (lf 141303956283609) (lf 936836693356052500) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 57727649128487) (lf 1135043458626453624) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 8855365006862502707272) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 122608297689148) (lf 7449927719) (lf 7449927719)) (node (lf 3227907) (lf 140749837697080) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3227973) (lf 1153049059096592422) (lf 872488965)) (node (lf 7583834161) (lf 136353267253326) (lf 7583834161) (lf 7583834161)) (node (lf 8781650092566125297806) (lf 1099000914021089292) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 1153011673687425032) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3506545) (lf 1153049060304551992) (lf 1171471)) (node (lf 1515577) (lf 1080980466318344232) (lf 1515577) (lf 1515577)) (node (lf 1777815) (lf 130856850292846) (lf 1777815) (lf 1777815)) (node (lf 68727597867123) (lf 1153029266142167052) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10805747853) (lf 123156846370912) (lf 10805747853) (lf 10805747853)) (node (lf 105565935583414) (lf 9298059833138968330294) (lf 105565935583414) (lf 105565935583414)) (node (lf 843877) (lf 140752455024682) (lf 843877) (lf 843877)) (node (lf 8255332411) (lf 1044925284241702948) (lf 8255332411) (lf 8255332411))) (node (node (lf 10994520702000933650442) (lf 12483657786) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57729259970569) (lf 9298240000213807661152) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 1044957721847988286) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326221) (lf 1062957274937262148) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 7674674293757002055728) (lf 13221601413)) (node (lf 133603213631667) (lf 116559775957032) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192781) (lf 1004407180038225934) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 7674647250169005228040) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288457225) (lf 3391869) (lf 8560172060188781084734) (lf 3288457225)) (node (lf 34638710399027) (lf 954865387127341114) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120967257) (lf 1062972118612672548) (lf 8120967257) (lf 8120967257)) (node (lf 16980582645) (lf 1098966279539032078) (lf 16980582645) (lf 16980582645))) (node (node (lf 417827) (lf 1008913531397734458) (lf 417827) (lf 417827)) (node (lf 141300197744825) (lf 9150485882748046737466) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990891) (lf 1062972119417978928) (lf 1990891) (lf 1990891)) (node (lf 141304224768237) (lf 1098969579281874982) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 130304007577771) (lf 14227767342) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595131529) (lf 1004400582565707784) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 140751650029648) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522847) (lf 140753461575790) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 1153029268558086192) (lf 13356032135)) (node (lf 134152767963284) (lf 954863182198259752) (lf 134152767963284) (lf 134152767963284)) (node (lf 1728595) (lf 950356288330924052) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 1153029265873731592) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013707411) (lf 13087719478) (lf 8707908152260916215888) (lf 12013707411)) (node (lf 102816351084699) (lf 927841584031383598) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056415) (lf 1004410480183771174) (lf 2056415) (lf 2056415)) (node (lf 16577880247) (lf 7674701296663068655630) (lf 16577880247) (lf 16577880247))) (node (node (lf 88859811120685952419553314) (lf 1135017070347386952) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630403) (lf 927847081589702720) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1098994319501459506) (lf 15906709733) (lf 15906709733)) (node (lf 141304224686305) (lf 1044931881311469616) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 26941189349391) (lf 109963645616186) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893197963) (lf 1099000913752653832) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 5239505895649074839560) (lf 16040943787) (lf 16040943787)) (node (lf 3260715) (lf 1153018272636338212) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3178813) (lf 7010555472807673069606) (lf 1335429)) (node (lf 91277957943850287122169870) (lf 131954818023496) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920481182758551566) (lf 950363984375562252) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1135039063399416036) (lf 882793497022201864) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476787339) (lf 3195245) (lf 1153051258925187122) (lf 11476787339)) (node (lf 105015642841239) (lf 109956263641128) (lf 105015642841239) (lf 105015642841239)) (node (lf 974937) (lf 116010289201200) (lf 974937) (lf 974937)) (node (lf 1990771) (lf 1044923083876270092) (lf 1990771) (lf 1990771))) (node (node (lf 1269787) (lf 16912449571) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 1117005965339246638) (lf 4362592303) (lf 4362592303)) (node (lf 193520556802136) (lf 1004410480452206634) (lf 193520556802136) (lf 193520556802136)) (node (lf 9445854497302812360920) (lf 1153018271562596372) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 31339370061861) (lf 12482723880) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893181639) (lf 9298276015816687157320) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 127557509644348) (lf 15638257831) (lf 15638257831)) (node (lf 3293443) (lf 127554087092284) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 1153019372550635562) (lf 1409392645)) (node (lf 16107577516) (lf 136353669906516) (lf 16107577516) (lf 16107577516)) (node (lf 44535523156041) (lf 122606285078542) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080995317913796814) (lf 8560036922513145774088) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 647183) (lf 3277173) (lf 140750239547452) (lf 647183)) (node (lf 66524816023593) (lf 1117015860944044072) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827015) (lf 1004393987374891044) (lf 1827015) (lf 1827015)) (node (lf 68727329300565) (lf 1153052355886694412) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10335977612) (lf 107215269134382) (lf 10335977612) (lf 10335977612)) (node (lf 12886466742) (lf 9298086854736732602422) (lf 12886466742) (lf 12886466742)) (node (lf 876647) (lf 1004403883784994864) (lf 876647) (lf 876647)) (node (lf 16980598971) (lf 140748495519780) (lf 16980598971) (lf 16980598971))) (node (node (lf 90068884532267569981440010) (lf 13825835086) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135754527527676485877768) (lf 950340894362599432) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751456828358694338600) (lf 140752455188542) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522833) (lf 1062963872007028816) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1105927) (lf 3391829) (lf 1153022671488221232) (lf 1105927)) (node (lf 16443187379) (lf 100059182383144) (lf 16443187379) (lf 16443187379)) (node (lf 6510223433) (lf 1044951121556996110) (lf 6510223433) (lf 6510223433)) (node (lf 62129454063665) (lf 8560117987306438590472) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435924489) (lf 3359103) (lf 8781587032269226901566) (lf 5435924489)) (node (lf 33539064422427) (lf 109962706124872) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885013) (lf 950352991003951142) (lf 16711885013) (lf 16711885013)) (node (lf 16980549845) (lf 6789194530728616263694) (lf 16980549845) (lf 16980549845))) (node (node (lf 1466531) (lf 900827140743299136) (lf 1466531) (lf 1466531)) (node (lf 106115288670369) (lf 1116994970222952506) (lf 106115288670369) (lf 106115288670369)) (node (lf 8929278100447367282850) (lf 140751649767472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140754468946164) (lf 93469226270762) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 97318390243469) (lf 16912449582) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906121) (lf 122604673794056) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925227) (lf 1099005866588143720) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 747687702123823140) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205152082650513412) (lf 3490145) (lf 9002947953457562779696) (lf 9740205152082650513412)) (node (lf 34638441930791) (lf 1135007169977434152) (lf 34638441930791) (lf 34638441930791)) (node (lf 1990867) (lf 116008409333780) (lf 1990867) (lf 1990867)) (node (lf 141303419347177) (lf 9002947931467330224136) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1243039678052057092) (lf 13087801408) (lf 1153051260938453072) (lf 1243039678052057092)) (node (lf 1126004372998078618) (lf 864793387331960878) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728667) (lf 1044957720237375526) (lf 1728667) (lf 1728667)) (node (lf 66528440393833) (lf 1153029266276384782) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 127005875298439) (lf 131954482479180) (lf 127005875298439) (lf 127005875298439)) (node (lf 55531042086981) (lf 1135012667535753280) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443613413) (lf 1004407182856798264) (lf 16443613413) (lf 16443613413)) (node (lf 141303956250817) (lf 140749300826160) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 61026184060967) (lf 123157785346106) (lf 61026184060967) (lf 61026184060967)) (node (lf 42336231399437) (lf 1004380791624548364) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 1152998479547695112) (lf 1941613) (lf 1941613)) (node (lf 3457327) (lf 1153022670682914852) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 8560118003799113007142) (lf 1335431)) (node (lf 3288719401) (lf 14227767372) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300559) (lf 950373879980359692) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135039063399366828) (lf 1071944681372106760) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 7453250302387237781643) (lf 3342701) (lf 140749836877880) (lf 7453250302387237781643)) (node (lf 105015642742935) (lf 113254932774952) (lf 105015642742935) (lf 105015642742935)) (node (lf 974919) (lf 10738098236) (lf 974919) (lf 974919)) (node (lf 8255332403) (lf 6789194529629104635916) (lf 8255332403) (lf 8255332403))) (node (node (lf 1269907) (lf 105564055535656) (lf 1269907) (lf 1269907)) (node (lf 4228341807) (lf 1080987063388209198) (lf 4228341807) (lf 4228341807)) (node (lf 123709622460577) (lf 1044957720505810986) (lf 123709622460577) (lf 123709622460577)) (node (lf 9445854497302006923448) (lf 1153055654958497812) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 57728185999397) (lf 13825065000) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893165191) (lf 1117015860944044108) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 130856849883196) (lf 15503777959) (lf 15503777959)) (node (lf 3416479) (lf 936853186835775550) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 3490121) (lf 7674701312056231444522) (lf 4630683653)) (node (lf 11289668611578869858322) (lf 138553498501216) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53331750412361) (lf 1004396184921784334) (lf 53331750412361) (lf 53331750412361)) (node (lf 131957436235982) (lf 6789194527430081380360) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 113259295359110) (lf 3375481) (lf 1044949469739221052) (lf 113259295359110)) (node (lf 1405189058262908968) (lf 100067101294638) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1630359) (lf 1004399484933111844) (lf 1630359) (lf 1630359)) (node (lf 13724936103172250566740) (lf 801728704132038670) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 157234323734542) (lf 136352529055790) (lf 157234323734542) (lf 157234323734542)) (node (lf 35738356260913) (lf 9298276005921082507318) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892581) (lf 950367285326413872) (lf 1892581) (lf 1892581)) (node (lf 2072701) (lf 828753601639153702) (lf 2072701) (lf 2072701))) (node (node (lf 129205167022219) (lf 16644407416) (lf 129205167022219) (lf 129205167022219)) (node (lf 110514274869385) (lf 1004392885984198664) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 1062972120760156228) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277077) (lf 1062977066146562152) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3539285) (lf 140749300006960) (lf 9597689991)) (node (lf 12416491669) (lf 5100650536) (lf 12416491669) (lf 12416491669)) (node (lf 132505178595529) (lf 1071979316391034894) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488242360368) (lf 1044909887320457224) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1225023082331226124) (lf 3473791) (lf 1153051259730493502) (lf 1225023082331226124)) (node (lf 67624193450027) (lf 123156845822028) (lf 67624193450027) (lf 67624193450027)) (node (lf 761931) (lf 950357389050527782) (lf 761931) (lf 761931)) (node (lf 991351) (lf 8781442890692871716878) (lf 991351) (lf 991351))) (node (node (lf 10773348921001831055364) (lf 1080971125838446656) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 869299194036617376) (lf 9150539925943575281722) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7047258181) (lf 1004407182454145074) (lf 7047258181) (lf 7047258181)) (node (lf 210014909153390) (lf 1098971778305130538) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 792728653582860428) (lf 12214435894) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8560262138234951729288) (lf 950373879711924232) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8255266859) (lf 1071986467847127148) (lf 8255266859) (lf 8255266859)) (node (lf 3211559) (lf 8707610890496253411364) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13422895238) (lf 3195235) (lf 1153049059767681072) (lf 13422895238)) (node (lf 93696104730989123407855638) (lf 954865381221548072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 1004417076045676564) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347121) (lf 1153051256106614792) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1220755) (lf 13423370312) (lf 9003074085033454960744) (lf 1220755)) (node (lf 173727132655674) (lf 1008908577555300398) (lf 173727132655674) (lf 173727132655674)) (node (lf 1126021966727823514) (lf 1098994318696153126) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 13872496543863466033208) (lf 8781713106670514438158) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1035927981061849222) (lf 1080980471888609364) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115943859833552900) (lf 9150539929242110165056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 1044951124375568440) (lf 16443547813) (lf 16443547813)) (node (lf 1157563659344281792) (lf 1044932980823097394) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 34637770743847) (lf 109964048269376) (lf 34637770743847) (lf 34637770743847)) (node (lf 59929625468997) (lf 950350790235832332) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016824881924623630630988) (lf 7674485120582419595272) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3162419) (lf 8707718976887310499876) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p35206 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45b48bc8e5504b6393c72e80e9059e09cc19e823f22771ffc573c78b15c7205c17f47a98bd207120dfc1bf1cb909ee074823e837f45b40df87a91c7a09ec73b8ae322da09ec73b857f02a22b96009816690071e544014ae382a2070489d825b0f83048c17b47a9a2da45e472a81bf1cca0cf471a827b1cee15fc0a5815103fe0b443d08df50f4b01340b347a1810e0bfc0d783a5a312205a0dfce3502962934702916d22f239541d28e731cba06fc71e87a1005a013402a8df51cd6021c2b2840322fe029c72787a901d209d4169878b0ffe08fa3d0c27b1cee15fc8b6878d82a2059a0dfc27b1cee0e942bf8e3522da05440b38e7302a2004c0268055038a37d473585ef080606fc73a43a59cf245b41d242ef84b6393a13dce35149a38148b691791caa054435682ef04ee399413d8e710aea45c40b38e6b009a11fc56e867b15b51a668c487a884f745b48bc8e5504ee399472e827b0e8a39cc73c83a586a61f0213dd16d22f239540c9858d0df215745268e050f1a16dc1d088b30d7e22c43c5916d22f2395437c855d149a38140c9858d0f1a16dc1d088b30d7e22dc3ca88310b6609ec13c8277075a0e9473543ad86da01542c08388874b293470283a1116645b48bc8e550df215743568bdd17be0da41b9803f075a0e941bf84a510c2218c3d287a110de23742498ae50d3239cc1ff851315ce39e43b58ae28d3321f4321858d0aba052c2bd86190bae14f434c876095cb45b457248b388f611fc735836d00aa16041c5478da2da45e472a86f90aba2934702888b0f1a22cc35f847b08fe39ac8c0c36d00aa2b862c0838c911f0b9431f47c18cfe08e2177c2ef1c69124626b849085df45b48bc8e5522e239ac2b482ef1ce21be472a81930b1a08dc32185b3111e1e5440882bb067608d23ccc7990f81187e2bd916d0e7e39e433f861e85df2934702916d22e239ac23f86ad02a215d40b3804d15c22b74177873f0c3d2b766fa8e6b17be39cc201849315b90bbe8b691711cd62934702847f0aea4604727815102ce01346fa8ae1002615a40a582ef1c7a021c30c85490bae178c2e68e750dea080c35f81b31162462646487e885df17a40e382ef026d2b8672e8df51cd61ab433d86851ce61d14201875d15c146060a58a4d1c0a45b48bc8e5501d21a6c13a82430ffe1e2c41588b122e239ac1b48569007e11fc35d837d0dea1be41d08e711cf21a142e94a4da2da05440288a4d1ce615ec0b34a4d949a37d40978e18949b460471e805122da45c48b681511cd6100c0b3916d22f239540a8853f0a8215d47388a4d032638d48c3c17d003607128c0c087230239728c1d131026d45b68b68e6b0b0207647398e5d03ae37d40e58e3d02c6021c2ed91811c0a460c727825b17be461a3d6c86d0f59461e1b68389071a461626a848ea30700dc1b68087029a0b4c07481b50fd21e2c3dc80fb08f60e328c0c5db029a097c12c82651caa393c73b82d30ac61d1434d81b50fd21fb43c58791102e22c440083010d720acc120516d83ae37d40e58e3d010e076473985db029a39742b28403007645fc72782d3036a45b43f4517f80760da412c825b1c0a39dc23f80a706fe45f63d5917b917a20ba8b6c78b22d945e60a891711cd645e4009802d00a2381412982611c9e39dc72e814f01d21a6c23f80fb0f721e2c3ff8245059a0b4c0e08e3ca2f345c4735815102ce097c12982610a8215642bd8e051c9e39dc72e8e7301d211fc0a7869b0e8a1af4458878b0ffe091416682d3038638f28b8c15100aa16040b34adb847224ae1a88e18837f2b0c4958203041e38f46ff81bf012e07020dfc5ef1cea17cc5f081bf158645c405e806b0c5e10ac56d5177913245d645e87d4a2e701a405e51719cea2f84217862f15b545be2b3803d02c145b63d480a691031e44440853ca2d717bc0e251698c06459e3f488c91129459626985268c37186c2a0861e9737053402e820102e12e3e3d880c591b21f12061c0c3003603125c2cb9b170a2e2421e8b8e970b114c2238b84a2c70adc1598994a2c30ad44ed4b9b88b211342208b9aa2bf440c37c90b2a2bb016c2c68170a2b7058c081826ea2b312a425391578242455604e84fea2a712a42538091024204da8a8c0970bd207228a7c59b0bc619028a6c6df0e02452e1a488c3118a208a8a4ce351c8a07ac71e45d58d06174e2ea853f0ba5451e11791458446274a56ac22715a9450e286847309a6130a8a0c18f030638b2893c50f224d44fe1e583bd098518ee2f7863a9a83350469f84c2982f305c60c84c2a27b0b94128854f039144ee2f881c4a2730cdc664513785f60f8e39d87390aad0f761f184ab07b944d61b684890afa0e322f6c5ed0bd613fa899c3ed09fe17ac2195131823e0484015512f90e216ee46888568b7316ec29785b8a25b2344438485187ce101a3d1c7a310a144ae2518760a253143422e9127872e10c2892c3970a1a117421651238e6e1d6a890ce311c7e064c723463f8bde072231ec63f0a9218f288fc11d0e5a04fc88ec76122371f3443c88e085eb07040e281230be217cc27f42f385ea13f417951198bb6180288bc5870bba18c2826c2232099445630686150aad444e26385010a2d444628184510a31443e088813c812b39d473986491c890246048809509fd44360a6820705a206c2885c14902bd) (ReplayFast.packedGroup 6 0x1b403787110e0e130a16bc7bd1bea0dfc52881d31c7a021c0a6919d0af639741778e7714aa39e439f81bf1c8a0d0c157826b0f420b3416882d71cca1d0c0d987e90f161ee43fc80cb1c3237fc3a386172333190c33b8231034a39c23a3cdf51c0a00dc0a88bdf17c215443a38add88f611fc3cfc38d1cd51d1e2a8854f06aa03ec0728251028e0a5c14c8521230601ac26147439cba0bbc73b8a550e8e1d0c5ee85dd0bc213ac433879f11b61d8a52ac37f0af61ef46fa81bf1c8a39741a182ef1cee295456e8a5103a6096471e919d1c0a05340438309102e20643c587910fd222d40d9853b23321af256ec37f037e391472e834305de39dc016805500a239ac702836908fe0c2440c8791105e22d41be86bf07421bd437c8e711cf219dc2e94a55855e0bbc7278a5514a201441354a55829e0dfc0df8e451cba0d0c0e98e3d233a46a21bfc37f00aa0db40df8e451cba0d0c1778e771ce61d1456e81650ac60e341d6847b09aa46e412c8e4f0d36295435e51b997be123a303c89b0f2a206c184437f837e391472e834305de39dc739874515ba05942b187bd1bea39ac1b4803b08060dfc70282591c9e1a6c8dc837b074246ec3ca889b0c0e190c32980951ce216442e751bb9cd60da43de8df5007639cc20182ef1cee158c0df8e451cba0d0c3a28add02ca0dfc70282591c9e1a6c8dc837b0742206c45b83010d720b3c37a86f91cca38647388e790ba20d542cb8a8b031638d28dcc2ef1cee397473987450ac606fc722882f10621e443ca8899116e181c35c86430ca6025437a8e71236b16442e651af906246ae45188b686ff100c01d83690e8a158c23f830906fe45ec40c4add8f7a0bbc73b917114a239ac0288e0508fe2b723dec1bf1c8a39741a182ef1cee013452881d103ba38f48ce8e73029a1d143de8e0504b2393c8d4c2d30c3e0e9418047bd809a29441778e7702ca1ef48ccc47b08fe39ac529c36d07191ef60df8e451cba0d0c0268a5103ba0bbc73b8e730e8a05942b181d11c7a176c0a6919d14a606940c58e711c6a4664300889511321e2c3c887e90f7a06cc00180f9801603e28ccc59705de39dc72e8e730e8a158c2ed814d02a2190c2e686f50d7e22c43c587e90366464604491b71bfd294e1778e771cba39cc3a285630bb606fc7228a530c86194c04a8e710b22173437a86bf14ab22d43c888190611294e30082312362225a528c1bf1c8a39741a182ef1cee05440b385750af639c47398653034a1d145288a4b14aa1dc434a4491949e1244529517f81d220c43ca87bf01f10bbe72e82ef22fe07446fa91a9059a46ac0df857f05de45fc0e9919903a239140a891b5012e18fc0e48e750a9246dc71a814b0b1e098412d8e551c9e0d0c0c591af232146de034817ca36b37d40df8e45019637fa8d8c8cb0ff546ae17781bf1c8a05448d582cd236a38d48d8817d003601a431f8dff03fa39d28dac1bf1c8a05440fb81f5236739d46ff80970c7d46c60df8e4502a215242cd81c91cea025c0fe8dfea35f09c413a8e35235b05e40bd801b0a9207228d5c2ef22fe07446fa91a9837e3914132826104b6381472a8e4f006e0d0c07491a785fe20643c887bd01e946960bd91a38b2e39c28bfc2ef0afe06fc722815102ce0994130825b0026381472a8e4f0686053c8d082ff102e1e2c8bf87ff1c6a09d413d51a182a20b340e042ef8afe06fc72281511c7a05348ce82ef02ce098412d804d1caa393c72e8df506860b4c3d042efa33a38f40a681bf1c8a3974177861f0fd209843c58e55102e467e1a182fe85df38f416982eea33b38f40df8e45229207bc8ce80691bfd467671e81bf1c8a05448a481f102fa166c73a489f8f3a227a8c8d1910461466e46487dca2d3021c2019169036946667398e450c86194c04a8e711cf2465e2c891958e1a17328c9c6651cf146463fe816f0fc31e443f048878a7a1e74443518f8bb606c28c5c6430c7145e630b916d8bca179c27f4ae58bc618e2526ce3d1c8a45240f682951cc922ce2ab802b02ee155c01586f1022a0aaa30fc61f036237d42ed81dd1ce5187e04381ae86071f7c46587ea837f45b40a881bf230e38f41818e650c3e059c0088179052a393c45982d31cb922ce8b681bf230e38f41818e6502a2187c0b3801102fa166c73a85dd02f20a54727804d1bea021c1389191149a381413d88010f221fb40da4303837e464457283028c3f2934702857f1cee45b40df91710aea0f7445991791caa39c437c85590a7e461c71e91911cd600fc1b4815102f605f402b80691bfe02248c7861f1cca0a5472780e90d36003c35d918b0f11463e1388a4d1c0a15fc73b916d037e45c42ba83dd116645e472a8e710df215648c883031cca0a548c7518782a245fc0b3853f0a82461a8c8d16d02a205340a78e3d1c9e45fc0b3853f0a8205ec12381c2a2ff0044009817d0a920712572d16d02a20b3430f8e3d038607042a08ae48c3f0b4472e4303949a45b48b88e6b22fe39dc8bc8e5502a2187c02681670aea15ec7388e730df20c0c72e518f9c9e1a6c13d86bb231b1ffc8c5c8c911610c0e702847f0ad2395419e87450d7e22d43c888190605187e5268e0522da06fc8b88e6b22fe39dc23f856922f2395472e833d15ba15ec30f830310321e4445a86bf0dea1be473885970cf617328bfca4d1c0a)) (q (ReplayFast.packedGroup 6 0x1f748ee87d5117a22640ab80ef04ba39dc3a291df23c639948f28e35030a44f4138824b237e072431f85511cea00ac2c7805702e546fe1418e55037e38ac0c28149039e39cc2b381cd1bea00e40b087d5117a22643e888c90fba055c01381bd237e161429b858d0aae181473884030ae639aa89ec0ef02ae2f7c5f08251227a1aa48ab409b813613fa8f2c157052a094489e854b003606028f1c745037e38ac0a4856700720a0c72a81610faa22f440c833d061147860a48185041a05ba8efc1bf1c56159c00980531cd6100c30285d7039147760df8e2b0292159c01c82831caa05843ea88bd10320b341728e65067a0bfa8edc097038947663ee87e92389475e8c487d0a3ab004405e51d390da20ca8e8c73f0c2e14fc31c51cfa3361f428e6c14902c1472e3ea88bd10320c1a8e4c1bf1c5605243ee87e902de47141068e3d0c7e39d28e3c093038147160ff82d1036206bc29b800702e9470e2ed8604a37f055c0df8e2b02920724011809704a237fc138805d02e546ee0e681c6a35319148dd4283850609547028e5d04ae39dc0df8e2b029215ac01e81610faa22f444c8e79237e190c339867f235147063a28600a37f0a0c73c8359047546a673a8e730e8a46ea45cc36908fe0df2141ce45037e38ac14181831c6a0a140ab819b23490a0e7228283237e0a140ab8179059a06fc71580691bfe397445c87d10faa232445e87e9103246a471e919d83de02248ce51bf85060a140ab91bf0a9605ea8dfc157050a094400e8178a37b055c2a4854f0302007412851b99cea3994886c5dd221946c63e991b10461223e0ab801b004606042a58250850739140ab8e35050607d48a481f703e637fc73a8e65012e223a141c28311921f4445cc1bf1c56187c12b8e768f2315dc0df8e2b005a010401e8e6b1c0a0db4244838c8c3f05242b5815c850738d47228157037e38ac0a4828304aa095c7028e5d1cee1e4445c8e3d23720b44732861f1cf122e60df8e2b0292397401e815b0faa22f444c856b237e17bc2f488b9237946fe72291bf1bea032c6ff8097039146fe04981c8a37b39cc73a8095237717643004791837e38ac0a48e451c0a00f40ad87d5117a206471a82cd237246a471e42838fd21f740df8e2b029209c43c8828302da161429785370b1e399400080071cea057c0d987d31c7a232c2f787fb1cba0cfc8c58230a3731fa43ee81b1035e14dc0038170a3530b341728e65067e0bfa8d0c7d5117a206417f519d829206ba8ccc6430c2d1e460df8e2b029209c41428e35030605ba382c087037e38ac01c81490fa21c140d9853102c11c163e881bf1c5600e473281490fda1e4440087051c6a05840ad85330ad6061473b8e551cba0b4412b8e4f04fa090289ac6430b9922ee26a84c28e0b1f440df8e2b0072399445d8e71226a393c0bfc59702a606fc715814917be2f840b085590ace15ac2b68e731cee39ac352836d0aae182c2e685cf0e0a44fc14d806d02fd44d645d8e710b2e054c3e881bf1c5600e40a482db02c214cc2b5856d0482091473b8e6b04e203a40bf8e05002244d245dc7d1037e38ac01c81490ac20582446c06f02fd1e7602991348e431e7445d47198e3212b43904127917a2232092c127024a00aa8bfcdff0b362b9e03481808f430534168833f0f412b862c885e30cc618e252ac14d0fba1fa40b8800703651e2e3f4878b102e0c22528c7ed0fc22e6a527cae70fd122e63a28e728f131e2400748b186760cd2418c0cb1be91ffe73c87bd8b2219ac31c4795829609d412047478d4a39da2f8c8bd103112462c3864d0b650bbe2f884fe85af22f444c41bf85de39dc0df8e5509220b5c0288e0505de39dc02a8e6b08fe39740168013037e39540b182531c9e053c07480fb0f721e2c3ff824505a6468471e474391921ffa35dc33f05a20bfa16bce7905de39dc0df8e5505ae124634d849085af06fc72a82d70923094c72742d79cba0b5c70281bf1caa053c07484910f161ffc1228243059a0b3c1388e650c3f0d3c19845358d7a03ec3cc88b889230bbc73b8e5d092239cc3a2856305ae381445886bd08f611fc735836d15c1124616b8e05037e395472e82ef1cee05442bd816703a6094c71e919d1c9e0534169869b01d2091430f837f900222f43f642d7837e097c72a41bf9cba0bbc73b81bf1c8a05445ef8be1055e0d0c3de8df506fe15ec16b85310a6614d42ae85691ce239ac02a917103a638f48ce808703661fa43f6878b0f221ee440b88010922381412c8e4f05a6090473c827104ea19dc3a18e34892337d42bd8e5d1cee06fc72280f30f4209ac18482cd05a21cfc0658e651cf238646ff87470cee185a16bc37f05de39dc0df8e4517be39e416b805500a239ac702847f092239c433b8bdf037e39141778e7705ae014470280551cd611fc2488e711cba0da401680191cf20dfc2bd834302a22f84527818b1c6a1d0c2cb85cf0b9a0e8437a837d105e20c48bf87910f2a393c40c88b7052a0bfc35d8e650d2e0b442ab85e91c79293e028805502c6124c527449180a201540d286f902c6124216bce5d05de39dc73c837f0af606fc722834302a22f7c5f08a5103a638f48ce814d05ae0964727869b05a6187c3f487ed0f161e443fc8801048209c413982751c32399471a835523321d0c73881a514b51d0e2cb817f0b9a) (ReplayFast.packedGroup 6 0x1fa40b085d70bb639cc8c991d082c3008c0df8e2b1c7a055c0a481b5036202248a48a4d22fd008e0df8e2b0f2237d401c91d5149205840a48023059a0b9471e815b010e1f4446487e9036a176c2ee8e7315b639d2011d1d50e0a1f4446487dd004638f43cf8e7880474754524816102ae06fc71581490382070c01180970a9e17bc12891e51bfe39d41388e35041e01740b6479f94920d4c8ea87050fa223243cf86731cea177452a8e35052a0cba3cfca4906a647223c8c15702c22b348e38e3d1cba469473991d50e0a1f44464879f237e39d42ee8a550f2238d28dfca4902c22b6e3348ada8f3f469473991d5159a1c143e888c90fd229240b08157037e38ac0a48dff01121fac71a82950f3e06f473a859b0cd2060400e82510a8618628d2d1d50e0a1f4446487e91492055c0df8e2b0292176c8d2801b0106023c8df81b2a34b05848d285db23aa1c143e888c90fd229240b08157037e38ac0a480890fd606cc71a8209052a39d42cd8181002202b2566d1d5149205840df8e2b02920b341728e3d0e0a1f4446487e9159a39cc2ed91d903692b3652482e51c7a06fc71582cd23aa1c143e888c90fd205840a48acd035e47660418089234b46946ff51d594920a0c72a81bf1c5606140cf8e35234639c2566ca4905ca38f40b08157159a006c04791bf9bfe08241008e751c6a166c14a8180959b46946ff8209159a178c73a51a5a3aa02b2566c209040239d471a859b0cd218e22f8c5f10fa929268df8a48949713742614a4982c2399456691a514960c4452451a5850639540ab81bf1c5606140cf91a51c692b361238acca393058411c51c58bd2070a566ce651cba2b348dfce1906ba39e2566c2831caa0cf40b08157159a0b4471e81bf1c56292c0c281c31c6a15240e0801b02f946e61388330a347055c14a859702f539de16682fe9257177452a41b78bc6079a0bfc157037e38ac0a4817f02f60074034854b0b3609446ff8e75059a02242ee8209036d06f62ee8209011206ca0b0c1bd1c7a24ac71a816100d205fc72e479180d205fe0bf87050fa223243f4815702fa05e42cd829523711d1e2cb91b682ff0a0c72a8157037e38ac0cf91a302f905864958e35037a38f46ff8161040a08243a38e6482c306f471e8089125638d40df8e2b029239740b0817f0e0a1f4446487e9036617743a3ce750b362b72382c1bf1c5605243c8417f837e38ac0a48e6505a206bc3f687e9117a23243ea870502ba37d42b381db1ce505861418e55037e38ac72e892b1c6a05840de8e3d02ae05240cf8e710b2e2b74732833d05a206bc3f687e9117a23243ea88170e0a05fc1808df50082076c7358e7306da15cc3a287470aad24ae0de8e3d050639544958e768fd7017410081490fd605c4297853702ba475c89e47eb82921f743ef88c911961f443f5815d0a6244f273bc1bf1c5606140a48e6504ee39748ec88c90fa21e460ae861f02b6159c73b87911ce524ae49581bd1c7a46fc73a8e051cf146fe1418e55037e38ac0c281490bba080c2c78a5502de23243ef87d111961fac0d9800302fd24ae495919584e20cda8c8c099084a206e05e838d80ce130a173c8a3103505860de8e3d050639540df8e2b0292175c1c68df503b639cc72e856702c238d40c2815d0fa223243ee87e9116e399452a8e7512562f7c5f0833505ce17b289ec089040206ca52ac2030b1e2952702c67306a608ea45bc277238905861418e55037e38ac1c68df51cba076c73985670bae15240de8e3d029222dc0b0800315ba399419e82d1149e06d256ec157052a05ea45bce5d0bae06fc71581490fa223243f488b7036a0b343cf48b78a92055c8c8479f8bae06fc7158149036a0b443cf8e64871b175c0de8e3d037e38ac0a48039010e0e3473985e31cba39d40bf87d111921fa40da81b3221a0b341018e651c6a1e7e14a91bc82ff0a0c72a81bf1c5605240b0815b0ac20614738817f1c690e360df80a1037a17dc0f341bd8506055c0df8e2b0292073c0e68e5d1ce637d42b3803902c21f543eb88bd114622643df91dd227a38141c681bd04a2008c00a802901ca09bc0e4863f01f615042eb8e7508f61e7c30286030e7e191436d8e790e1a39c23cfc4030f3d0e360df8e2b0292159c01c81610fae228c45b81570a86153c2aa86970d4a072473b80130e8a2b7435e41bd84e207346fa81bf1c5605240e78e730ace00e41418e5502c21f5445e87ab0fa223243ee815717be2f848ca8013004e020c0de80a704de100c735857d071a0e242ab84870b0a1bc41cc83e10986165c2c882971c6a39d48f08e64a32b09c40e68df51cba0a0c72a81bf1c5605240e78e730ace00e40b087d111921f743e988cb101a055c0e4863f0a8215242a885d71cea46fc39f87451cee39e48ef8e65067a472471a829b053a478c0cf8e710d0a46528f1c2831caa055c15d86f51c321b6c1ae8781228601bc0be51c9850639540ab81bf1c5606142c791c8a3bf09c40df8e2b050639540a482951c6a06142c7816f02e6083c02b80bd1bfd46fe0df8e2b0292159c01c82831caa39740b087d7114622dc3ea88bd103222645ef8be10612181430091a9067a39e420186431ce239947358297053244fc1c285cb08f61bd438686bf1ced44f61418e55037e38ac0a481cf1ce6159c0e68df5007239740b087d11192))) (q (q (ReplayFast.packedGroup 6 0x135c91c525782a209a292ac71f0b2a130a0b3c26902ce09aa929c80705011e5e007886d0f2d45ae0aa916aa4a3060c7b2524f8652443a926c1a91c5d492e23880f30909217643c885c9053174c7e247b790521eda424c8d91091492639b86cf0ead491e0228078a48b01d44d952418dbe49023d4c1550f51490e3b79206a4670c9c91952418c52197c3b2923f9c6a229a91cc473247122ae45688aaa47b12bc260871aa4771bac2de8716a30b11cc36b9184a4731b342475121a03606a4890523780e60f8291ac827069148ce0b58280a24f117c89348cf91be1fde45687f6854b0a9446751c9844602d48e48346a4632934410522f864648828efd2130dfd042608491dea45b09bc142826ca4570f9427f52298e6e45fa8fec5050e4a47f2913c4e90ec1489628792238186310a3d2c7a504d615fc13348578a12215a152c8d111810a8e15184c10549215e39286df08e2132c35a8856a3d347a437d5221a23a04f290fc4710d6a121290ec6d7091d486e07992048fbb04f43ee8348a4331b7c3968760a42f1b7c37f4857890a215c42e88d110f2230446d88d5242b1bec3af86450e91484e2dd88c0911b133c282888ca42311cc8c2481391a2204a907c47106ea1202906c0430159482e71a88be90c3236443084a4a41313a45ee52078a1a118c26c8524a40b048c09948279052209a901c2230691480646f884f915a213a8ffc6d70ead47f63b091fb9c7a145a294c7730a5147e626885a90e011c16123826b04d2040c38251f7865645928fac32d06bd144e26684550a2547ce2888146a3e311dc27f51ef8b2e173a8f6c63d195d170e2de85c323d71ccc3ab51e9893e0eda0b3c10302cd479e376871a8eab1c945ee45c38b86155c30487350ea946ce26684570a2921de40f882511b221e43e28877236604f23e7c8290f9d479627e8756900f231440351e38bf64422374c6eb0dd2155a8f0c3450e5a0474886881ea3bf040401551dd8e6e1d5a8ecc81f104a236443c87c510ee04f427185168fab1f5446b51d58d72206445ac8bd116945268a487c4a3a311cc24751c9904a1f3409f51c79f0a0d0c7b4448b88e6122a8dfc87910ed46f6162871a81030e6c261407f80fe004404051b98c42197a8d9c4990a2d46c636186d10aad469612382f2a3271c9c17e874aa2ff091c17b51658c521d8a8a4c8d910dd44b628b886f221b23643e288d7111d1e9609b87a504cd39d643b8879104939ce26e85c90e3d22c645888568ef3143426d87789cab1c948898bdd1c7b21bc71ac8d911ad38ae12382c5054d37fe37383130ec137d6079813297bf21bc8894bdd8dce0ca43b04779828a1de2573c76111ae236440f834495b721c428b47ff8a1a1ffa566c50d0a5129561cb83e0949b23444674a49861a047409e47798ef214a2523c3b91077215c468883a90b3231442c492b88e2131c24288b7a25e444a3c8c7250f221d8446788b191a2236a447d12b02791ffe26d87fe911b1d2c28b912d119d20ce12382a690631b0436585568f9b21e43e647ff8ed614a23f4c87710f2231a3eec7c50fab236440f479f86220acc7c247918e4a1d2a382c57502cd0fc61f884fe8b3f14348b2415f8082057a2cec4d509190b7e392876285bb167c2ce84c2850717bc31c41c182a6167c446417f8aa61524031817c82c31d0c3e840958ade1732011c56f0c3100360df8283001a38d40e087d111921fa43ee8e551c56052404a8e3d0046399445b8e5c8047003471a816103821f4446482831caa06fc71580231c8a065c04a8e3d125639d48a48a470fa6232c3fd87dd029222c4118864303c2178c0bf81710b0a18e20bfc17f1bfe0a0c72a81bf1c56008c7228197001a02548a48a4703be023c14dc057017902560bf8dff001a38d40b081c10fa223243ee82831caa06fc71580231c8a065c0ab8149012a025c732863f1cea07dc2c7879f02de0cec8dc417f801a38d40e087d111921f741418e55037e38ac0118e45032e05240fa87eb00ba38f40b8858f0b1a39d473885ef0ffd00360b081c10fa223243f48157037e38ac0a4800d1cca0a548de888f02fe07246ff8e3d037a39d42cd817a82ff01a40bc400d9cba025471e800d04e207043e888c90fd205fa006c0951c7a07043e888c90fd2003473a910d1cb900361418e55037e38ac0118e45032e025471e81ed068207043e988cb0ff608c4321880d05761bd43ec886d10661f4446487e902ae05245ef8bdd17c218842cd87911ce6159c32985db231e39c40d982dd05be000c006808d011237fc382829b053a1b7c31c875f0a82236c2e588d1074244fc4338e6b09d60ffc1bd47918b36008c72280951c7a07b41418e55068206fc715819703821f4c46587fb0462190c5724095850639540118e4506821e443cf8dff012a024c418409582c20a0c72a81bf1c56008c722819702ae18fc0e485e901291e7e0b082831caa06fc71580231c8a065c0ab809722a218fc04ac095236207023c8c161004639140ab81fb03f246ca0b0c2831caa008c72282cd02c239941a08e5d23420702382c59715cd07061418e55037e38ac0118e45032e1c120b0c2cd050639540df8e2b004639140cb814905ca38f438287d111921fa40b08e7503e217740d84161850639540df8e2b1cba008c7228e3d0686065c38287d5117a206418087d11192) (ReplayFast.packedGroup 6 0xdea382c8e90d5a1ad44df86ed0e3a264438292ef045a26bc3a2832320b1485639286df24291d2e274811d0bf329342dd8509090212143a58749007e0bfc2fd85f910324c968bd837a959726e426389ba918f26e49928acb118e46fc88989ba95970abc16189910b561c0c92d86b515954c9616489bea6474734990c8350fb53c5e837847f1e2d4c7e2bc8388a5bb044496e531d919a1d2295bc0b7256d4a9e2838851254e1202423c84711c1484e24092130df54c6e3938836a633017c06052fba5f604ea98bc57d07094c569728136a62712f41f05311872e10aa987c4e508154c360278386a61715f41c55309816e04fa8c7c391231d4a9628084c708920dd49525307a4ca04ca8f4c0750b5e47a2982d1490a294c0e12786aaa37302bc06791b908654c060508136a5ff3ed47a381891e594bf64278874a5f7128420a52f98d5a1d6a97bd13102654bd6927886ea5e717dc97752f18832105c25084e702754bbe2d18661045a2642976c5e30c314bae27c875a948f0dd42838a4709054ba605b88c2a5cf477c24252e5809e0e2242ec85d0e914afe22f92bea5c7118c26c8526a5c320f41da52df88c6051a969c1230e6e4b4a96ec11d25254b6e3678718a5b3017c03d52d7909e1f2a040c06701014b563928bdca5a71d643ab84ff0aee179c30c524b8d5a492a968c5f701421032967c6ef04961aaa966c4e50ebd20be1b9882ea5970244056524f818a38d4904d209249d4b26269921ca58f134c29252c58aae4b0e1f6863308554ace43f888aa5371c9436f875ea23b02d4195911d028120ee1dc883b0901044e089929aa2d7025c8b54bdd86524acc5ee52c18dbe1d82213c5ed084e0fca95fc39708594af626a921ca5771c943a452b98dbe47f295bc39108294ad6024838695ab045456a52b391c24ac63e68140a55f136c3ba8524a55b136c3b58524a557140435a9113225f44bc2404adb890616ec56d52a9a402104a953c84510b54a9624185bb10e21452937c50706ea49bc241486390c62382951c4130cb21e8e3d188aea5431b7c94fc7250ec14a762fd865ca537092407852998afa0e2294bd21309014a5626d8526a5271cb418d9220a5231584885528f8a021ad4946c515225e121292ec493075a09ba92cc79710cd47162b98388a3771e243dc51ad818a21bc28d51a98e6e0bda8c7c3e7082545be12382a2a2d3014c1c451618c520c9c3b2515d8e4a47da8a0c573070944f6376871ca2670e5c1ec511f808a0124246406580ca130a56ac113005524ae2b291688b871da42e142f582aa0bd246cc11d24b92346264925891971b9c91948c98a0224aa3d0c1ed0f412316287913291870c8c88f415f8ada057a45ec155235922b62ad91a8914b05548e248a382aa46ea450c14b2279225e15b9160912706348a0427b84462b520a7c14f04f522160ca915c910705348c74879829245ba0b6c14b02d9090e0a782428483053c1204245829e091211fc14f047d05c60a5817082eb052c0ba416f829605ba0d9c14d036506be0a681ae836b05340da41b1829a06c21bdc36906f50df61b4837c82bb05240ae448588e21212240c4710901056e0a4815a90c721e4431483f90f220fa3c7c8bd0f1d203e45e880e90cb232c432482d919620b23ddc8cb0f751f4e46587d290ff232c44b4845915a21123dac8ad0f69129646284a48fcf23143f3487d918a230a3cdc8d10f35210e4688842906f236441b47f591b21fd240ec81d114921b640e8892906b207441a47a790da1e9a408c8a310211efe45187be90d32324434439591920e523c4c8c90f1121ae46488a08a7b220c29e486990fa14f2433c8850a79219643f853c89d721a4275486390d613aa41bc86509d51e6e43384ea894b218c2524395906e0e52007c79b001d1e4e3c9800e8f1f1e3c007528b8dbe48be396811d245d476e2c68173829605ca2cec4730b3914a62868528837b05340de51b782aa476a8a8c153236d393e0aa91508c7f055431f438586da0e121c5c36d07151aae23b86aa81e311e4078418182a60602295c50d0a55149e28685268a4b1434292417d82a605f20bdc15302f505e60a98178892711cc249448d88e612321f9c37107e50e1e1b6838687130db41c4442d8a1e10b2296c50d0a5907260aa81c8838705540e141c782aa071a0e2c155038910be287842e8857143c21544318a1e10c2219c50f086500360068e4e84a3055c128474782a61d1a8c3c1cb230d49662269258a51313742e4871ca50f141428b45c38d9e170c38c47a58246091c3d2448f89ae11cc083848ea50b17ec7c6528389ce1052247c6d3091d48ee3b486cf24761d5c93c9266a503482c37f527f808601e293ec5710db649ee2a585cca43b11cc083921ca4f3183c36a875ca4ef143c1cb84c2a4eb0f0c261527388fe354a417c5a307b10b5e16b882ea4e32354423c879108d217642e88d4a4df20ec1d9526d8d9e1c6a935c7d506911f1624c87c4a4d3207c1a352678e6a1ccc2ab526589fa1d6a41ec8c51079498e38088bf11af236446b8760900322f440052618fd21c028dec6ed0d9e46f218ec72d063a1b9c3b0512da25a497e24c849724414976267872d064644b292dc2b50dc21c0292cc5af00ea0dd41dc4823909220e2241c47109051f161a4881f1046236446287c5118604f42518700a473)) (q (ReplayFast.packedGroup 6 0x1a40635419a832360469b819b19895066a0c8d4b033e32faa0cc197034a3332a0bc19b034238faa0ac0332215504e0378069085946de2f481cf236d50462b3940d22ee180aa07c5870ac24ef4a06c0392215502e1e483aca4db1db493651ad816e11148d6813ea81318bc3b154078bc6185aa02c4d70d9a122aa01c635073a10aaa00c3cf0ae601241c552fd899a4f42979c4cd0a351d7e39692f28827110c31393ff0ebe125c24f851525fa104a9ffc8df11c2213c8df8413092a14520e1c1c30392024c0f447958d361e529fec0490ae60f3c1c453fb8bd215ec0e98618953716ac2d48a9a9f833f1c7b986531f814fe61198638a7ef094413653f5a7ea3fc47ee81911c594fd69fa8185033a38da9face57030e407a7e9c5790afa1d72718ce310336063c0d38e249c633f4c0d081891c613f4e7e98e269e4b3c9479e81891efd4fce13793f181de09429f7c18902b907fe0ff81b09fcf06240c78fe6a7db198c04a53eb8af61e327f4c189031e3fa29f4c81922ea4732820c2d320814a36263928ca7cf1edc43d53e58fd21c027e9c1951fa54f8e2698acca7c3164c37953df88a2116c51153dd899e145a9edc41709be14529ecc5030a294f5e281844f0a294f560678ed0a7a71a54210868ca6f3044437084cf06524de497ad2f50a2d4f462828514a79f048c09a53cd87ce189c20588470ebd4f2e392911ca79344543ac520b8e4a1bfc905875ea78f0fbc01553c58bce0fca9e1c4d507c103c6078802aa5530c9c95453c18096013c24652a98c5e0e441f392a90ecd4efe04780c0a77b16d49ddc86d0fb54ee63969386a6673d8c7b382d31ea5443e999910ea76f158488591cf02e14ed637391fca7674c841bd53b1884211a29d7c3e7082d4eb63098758a757132c2688a12a75318bc76651df8d6a477a9d3c5fb0e4e1d32296c4d908c614b28efd1df090120263e68808a74b033c76753a38dc24dd29d0c1df1c9e07a2575c32906560c8c575539f8b5249029cac4cf27294e7630981e0a737014c529539989c2145a9cbc7651c7b38f428a5395899628ca9c9c50709094e462ca859309854e3e2808484a71b131c2648a149ce715c4739538b829a057a9c4c15d061317c41845387a6be14526f6cde90e8a37b29c2c37509054e0e4588754a7030ca41958af0a5031c949408760a6ff1bfc3f4c7e90a294a9e1ba92a6a6fb02240f781aea6f7118429547a983aa1ea2998c09326614de627184e124414dde0dd8556a6eb132c35a850925cd4dce26c8acca6e3482c18e536f875e3eca9b6ce831bf2035475e536b872e117c1f0536988b614629b3c311022247641a25365870604142ce5363895614929a5d34b07b14d8616386ed26994d7e46b886e91b323644d7535d8d6a1bfa9adc4dd0b920f6218fc227063e41a29a9c01300f5479e16391e6801f20d400753358c521d9232fc2270c52197a8acc097005539ce2b7875c959710842354931859e0c02497c6ed058e20cc474c2470e3a09ac13480510aea1e322e1c9b1028a170a2fcc6810a49170e2fc89b10b862b2a190c72d06421d82304c7710d9e0d849a9875c8b8724bc2e189bb137226fc28093348b87170c49786ed058e1db44dc89bd0a0239cc30489b3135e46cc08e832310de0314474813e8c131bb4163876d02461cdc196875905f20d84304867b038a456438f492fa6b626ea2e1c92f15d224c416485c2a6b726e44d69359a5ea444a9abc06324fd4d4e33d8718a6a30dc427f4acb959626c49a89353137226ec4e089bf0a021ad499c9113135e21c409185bb090a03cc19682c3048e0bdc13582670e724d562bf86daa6a726e44dd89c11caa26b29a8c9b10bf226e44dd89c1137a14043bb8e55135a444c99c82c70dda21ec4d7934d0f6e0cb44d983611356115c10d80b513224d3e03a80e0a69b1ddc7394ad1a6722b428a9c32b22a54d2e0248a52a693140428a5347895610aa999d149222517e64d881450bf14ca688d87648bf326ec99485f913624d1c4dc850126724cca9a3cacb136626e44d684550a0214544378111018a48244d553458eda4922994d32913754d0e11380b501c14ca64dc89c1222621bc71a915d13554bce19091648f4b0b1c3d25209864a454e05a81408e0b0c6c08e886f018a443a2fcc9b10e0a17e456589bb09ba4ca44dc89bf0a02444c4378871018a38d42dd9209135a4bcc46c8485135e03cc25484a702461cdc19682f909fe454c2f981c4a68317cc04e81c48bf326ec565870509ba0e844dc89c1137e140488986b50e4a23642fc4833895e12b419688328bf317e4438533f863e04fa382c70513754cf640488070f9a4cde46e92088e0b1c144d889b90a024cdc99dc9af26730474191872d22594cde4dc911310de38d40629209265e26b2979d11310de38d40629209135a21d4455845b0a021ab497989bf266b2364999d32f135d4cc62a081c4a453048c914532f82460cb491452f38eda1c64979875ca65b048c39b932b84ae0bda994c9b9222621bc0628e3524120b0c4d653278aee4bbe2f185568e0b26e438289c0918f0a8c134874ba30e0bca382c50913622b2c46383a11376444c4388e55135a1c143a586ad0d6a479c4df4705874226c472a89ad222621d4455887108b614241ae83550e0a1d2e3a58725225a0c8c2fc48e9816a26aa433c86723a6) (q (ReplayFast.packedGroup 6 0x14c40f880f88a632f1c1e78d1e81f303e40d940058ad615842b685330a6215640168003000a00cc01e8bfb03e206cc3f6880117de364c63d8dc304ba358c169824497df0e245dc879d1bb24ff45f74bb997720f3c6414c0982921ff43fc91752312057c0ad815d000600cc01e85590a6215842b5856717f207545fd81f103652fee68b8c6d1a5612249cd4bf9990e374a498c69d04362a3418e81e903be3064498864317f61ff48ba815b17f205725fdc50d04620cec0a38bfa9263305425b84b90a1a12ec2548c0d02ba24c43e987fb1866302419d833f06861e1460b8c11058a0b941994c098a1e1434604864f08d2308260cc1f703fa3004a0e8bf6981b14342b0856b184a30bc619870d0ea61df25fcc56b185e1584612856d183a00cc01e8bb3287a2fe2604c50f181208c2498c15d0fae1f6c17391ab10da24c46194c0983fa4b52498cc0d182a14346048c2f04d21a6c614873f0d721bd43c2833b069e24c460c4c298a1a1df41648782981314343a9877d0dea1c342488c248d3b2a3418e84b70972143425d84a91bca1a746df87d10fb6466c44f8c09039e07346148c170ace46546009349185617646198353066e0a54145826704d2510c3c186cf0f09510e61486430d12180c61083f90f3a30728cac1cd0a1e50b45fb805d1a8230ac658863d184a08cc8ca91da9a830174107943698132a3434e8dbf0fa246246f2850f1812344c6a08db3037a51060618c4e9a83143c697c63d0ce636da604ca8d1b7e1f448c4850f17fa08cc1a88353018647b469781bd18c92ff65fe83368d3b2a3418e850f18121a740f08d071a821f448cd9189288235440de8c43011e031c034805719ba080ca1b54418a1e453c66e87eb24451a766f28c09151a075434e469f80c600aa34ecd4f0ace05743e887431a7a1a7c19d8337066a09c434e469f9a9e159c0ae87d705ce34f4a2082cd0d3d510617f8d3aa87f0d5464c469f866a32641aa8d588d3b0b341728d33048208fc34e869f01d604649104de589e213bc1858d5505ee091c52bc32b0652295a6aac32b1bc935060a484b7097212ec254815f02b6187c6a0803d1aaa1e74638543b84661df26f2c32314b136fe0a4815f02b60574019803d0ac215ac2b3943b190e076c60e8bb317f250f46174c8797d2321c6f28dbf287b1224a00543b9ba6076c612543981863192a1bc58f02e150d628786630c792ff65368334951b0c74546850d17fa50be0a38c8c97fb3234663833b1976143c0618c390112508465f8bfd03de0b3417f83a5035d50861ae8cd497fb143c0618c39197e07bc57d82d117fa332257dc50f016e2bea9afc643280d2ff61aa8cd4951b0c745fe8a8d283a30e49a481cd197e33440fe9432a693143c8d64a8d839a143c5468cb7197e07d4a1951ad8bde50ba658c50f0bde16443204a8d818630e243fc2c305550c7618e81d1151a0b3443f84b7097212ec2548323182e4d7c19a4aad812e18fa546c31d196207440e9887f235a13bc278934905ee30a460a9421065a2ab428784b9097650d45468a5b152a02ec3a28bf7185e507413082a8a86b14341a18c33182250c61628780a8430cdc9afc35518654d266148c1509de096c1728247185e1d6c60c8745065229da8d6d1ad1766143c06792d581862fda8d6c50f286230165fb809726312aa6287850d155210f4550431d863a305460284f109de4b5412c91aca5ab13c409b51ad85f630341698996955b1d6c54fc265026d0c760ee81d7063a353c69d94210a1e13bc54f91ad04b61d6c6aa8745016e2ab28d6cd3b09e213bc17d8d3305a650c28a4c74513512a7e0eb831d244929b627884ef235924860618c54863b50d4a1081dd10fe054428784ef09da1434536811d06461cb409f87cf11c62a7c4908aa9063a29c446186df156e0b143b186210c4e17d455a91490eee051a8a4c4b909522ace38f871b0b7a46c254fc11d064604fc062886f0a1e230c24b91490a36114454f4a7d898e4d22536c1dd09e213bc2868a6d15020bec123825b14e21d6c08892d5157129b60ee84f109de29b418581ed05f22962536c50f09e213bc55984a30dce0504062886f229229f453691ad848e0bea8a4c497088a146a559c50f156629f42229149150e1414392935f0a3145262878a7d088a13bc3ad86cf0dae2a1453f84cf0a0246b427493869567143c27884ef09520bec123825904b61d6c8e89437155a29dc55984450222131c9a49149028150de39291fd0932131c5ee8a6ea86b50840f794338a1e02dc53054318a1e02dc53e542f8b361902a10d421238150ae12d82a6a843077469181630152508468d942b178e50b40678c3ea85b143c061542b8a1a143c23283a108d2190c03c940b07aa015c031805f1a2e347c66c8c3f0aca16340fa81710b6a509643687e4a843143c06980db187e4c645e351c19962341c0eb8c049963072c0e88c08995b13c4099487f97f607440ee81d7192a32b46518c99284232741a1887f195e32646518c9d0686509243fc5db03e2192411887f90ff6462443f81b105a6326c12d8cb10ac64702a12c5db0a1e5094a1482310ff246240d98089018630daa14c50f284f190c31e542583de07ac61b8c912847166c8a85421994632b464a84f109de094c1308c9b05f632c43ad82d30e8a2a1aa0fc03902b5507628780972837) (ReplayFast.packedGroup 6 0x5ec0bc859700c62f9268dccd5030606646818bf51a2f018c0bc4cef89e213bc63f8cef0586094c17d833899ef062c6744cef800a33bc0ec8cf39ab236340d181a503162fd46ee8ce11a0533be63f800509e213bc25c84bb1906096c17d8339055236346778d5906a232d263fc00503a6072c63f8d03190609846ac8d8d19df068c0d28bf500c605f42cb8ddc97af34ec6ba81a3034a2f5c6cc8ce180c6321e2cb817c990737b46d34c7f9b4e35640c58ded04c2363263dcc7b03c232c49a48c0098f7143ca1a914f1803300463d8cb7033633da63dc18f03063332600ccbf1a96062466e408b89de4eb2002cc01000a143c63680c3011531b605a943298bb32dc0fb8cd0989b18a43138a6094cb29943178aaa8117022c1aa8c36800b13bc2788c4d05ee091c52b8d8f059a300419d800501420bfc40c9175283e2fe46644c4d9aaa143c6268d55285a02d46274c53840e081462f4c4da8665102619c34d069e32d2617c6e725b9092625c84bb054e092412588b2985711ec07e4aa9a39e3502490caa91a760cf469b47fb85ca0cd20fdcc2b0ff607ec49047fb8ff634f2615cc5f1b6607e46a84c218a0a4ce2600cc05180130363c08cd498131f443a18240980b14340a34c01800a13c4050813497f7328c64c834319392fe612c813697df05f40108556977305dc1544b8d8a024ce2546c32315ed24c602d9436924308441068c43283a33723fdc1fd03ee313ca0e8cea8d3b15040e4453180c603e62cd817c800b1a7400280f90a1e033c29880c318be18f43388c648fd7016c0b9431d876216d20b7c4ef0a1a1e0c3c286cf0eb503e6002869d04362a3418e80f903c2077c0b7942d0a1e1fac8a787fb187e07ac61d47fb83de07d466c47eb9a4e07bc62f416f82de349c6cf8beb285a317c3f58cfd0086143c28689211baa15840ae87d10fa646243fd919d059a0b4c1688d6d1b660a54199833b0462190c32b84691b952486031807d07aa034c6e5416f8a1e50d40b78d1f1242030c62c4921a86a143c3f5914f19ed05be287816f1262030c2b0815d0fa61fec5f78921046124c6287850d0cce11a2490c6571a3631543f58cf282df143c8a740f9800a1a7454680f903aa30ac5d99435184a15840ae87d1233605bc490934918012486287858d02e2015c02e8bf708d7025c063416f8a1e453c60081f5180903e6002869d04362a3418e81e901262fe43e887d70fb61f4c3a182e7113e21b43fd80f902de24845f5846b016a317a490c0930a1e4d244908bc303ea030c5da49218c7e0b342f7850f0c82161431e8643269232c42358921187633ec0fc856719d60b946708931029e0904634853b0d36180c680879d1a0633bc33883f919e524c6138833706760bfa490c1f518ba31642b385b50a670e8403f446b8a1e4c620b7c50f1b3e2f5c9a48ce903ea4c6462640f98a1e143407c82310c8650a45f58de10ca619546ea8dcb07aa11aa07cc0f90a1e030c19d8bf90fa202348cd8335066e06ec1388533269219042c2816f177114ce2868147195d03e619d850d067e03e2002c50f0186001207cc1471945023628681471949001618e8a8d0d3a24c4604800503aa0234490850d171a03e4299823106762fe43e8919b1a822fea5fcc14902be056c0ae861f007a15842b38bf897df0cec2868bef01a62fee0a38c3697df14340a38ca88a671a745468931000a0754046831d124214cc5c64bb9a86630ea5c6d433176914ce18e8a8d0d3a24c4604800503aa023449080f90a6608c207cc50f0a1a190c324864d01f211ac1ea8dd28a670c74546869d126200140ea808d124250cc2994aa9867e0d046ba4533989a0cfc29949218126055410d84f103ee07f40fd8533285a2ed462e8c4d1876313c021856700c605743eb82e718ca0bfc16681c3066a15441aa802b01fe04ca046c50f011a07f4061850f0a1a3194298846508d20e843418c1d18b114ce19d942d189a30ec6278343066e0a2c62445318a1e14c2046c50f011a033c298c0db124103e632786491b9102366048aa907423074287850d08d2190c11880cf067614340458683028e32aa045c50f28710016546869d1262086c18e81e1000a1f443ec919b2312474c07c808b011a30342878aa9019e036c62a808f017e015c034943719e511062ee81b2811b01cc28784b70a1a12a41ed83df0cf211a2045c531008215b42fb808d07423074045408d8a660dec2998c0d0a1e1434554808d0882115c5cc4aa98a1e1434232408d8a1e0232299cc0d0a1e1434232808d0a1e1434228843d089a2e32046cd1b17c217740de81b318aa020c98c408b8a620e841be837b08e2141c6068aa90bba06c40d9808d011614cc20588410e5a20da554cbc71a3e0f5468d853388a22aa2298cbef0bba345a07cc005009e15e45298389074203e460e8530800b056c002815c8a6330342bc804f071214c42ee8a530fa21f5c8c487bf0366000c2998107177103e61d08c1d0a62177401980f923ae056a298cd1f17f614c260ec5610c9a161c9de815c81f30e84606803302b61f5c3ed87bf10da03e42b08c198c9a30562c385b4981b143c0f881f703fa336461f8069277d03e607c8d1f17f70f1c06d8d1a81f311ec07c80db020e320c1e38c7e97df143c68b81f1037a06cc6298083000e50dca0d8cee8a67013c529838908f6))))) (q (q (q (ReplayFast.packedGroup 6 0x11a46e24bb58a1e14345d98be9007217642b391cd0fb6227c30283fd08d22f82100cc491872067c0ce8c5919c22ed20bad42d03f200142878175046618f41008cc7039631fc66c8c49196230ea663c0050a1e08cc31e820103f2331c66c8c49187e177467b8c3b030a2fdc0eb8c3899ef0cec04381b30fde0b9c18082d119bb30dc1a88c4e99b3143c25c850d097612a458a862716262c649368b1726f22bbc155835106a632d2663c33b18be33f46938c7f03b237842ed88a10fde0b9c1808caf05a20d446d94201998e336462f8cfd0402349a66cccd9041e080c61f4cd99876082466c4cc7839631fc6638c3b042233ac1a98d02998f083c6248cb1830a30e263fccfd1b1206146684175a85a00146218d3719ba064c6a58175041e08046a88cb11a0d05d669b800519ba064c6a581f90a1e14340ba8d510c7a372c336808b1a8e2c642228b2282eb50b46218cdd00ba34dc0028ce5067607e4278858f02ea06f468381d303a204dc66e8d3709de12e425d825904ca34cc154875b04ea2bd20bac7ed0fde1f841738175060209c413b82cd067234f25ebcc910316327243fc4b9097621fa576cd3b17ae33dc6ba492180d205e20fcc92103f2001427884ef15da32b4663942d1876062c0c18c4918720b0c1298c7f19f6313a63fc253058613c4277834f067231fc17d4ce989de12e496786ab049a0ce2663c92103f24892656c50f244650b46568c590b2e05ec0be82c300c631240d18bb4995b06940d38c49176a0b0c68b4bd3995a2f4c5f24c1797b2069c6d741f3867e07cc60b4cad834e068c6c04c839a7a30a618c832b182d2f0e5e18cdd1796061c65f4bc39786060c0c68bbe97872f0c0cc8cb695db07e428780c315d9305e5468ce9149d24860fc89210a1e030c1198aed980a30da490c1f90476143c0618c3706ba31920fccc8303f224845768db706ba329258ac50f016e2c52576caed190624846c781f909e213bc60b82f90a1e2bec17e8b05816e2c12576cc831242363c0fc80050a1e2bb460b8d13041234bc6d94c17896e12e425d84a90396073c0e68cc91b62305c2b380391b6e47340b786890ce61f6c3218dad1b66227c1fe8bf98bb2180a576c73f0a1e1434119863d1b66083c1048ceb1a26461c0e78cc91b621d146da8db706b21df46bb870d033e36ba490c32b190607ec6748920949f0c641948aec9243143c19480b715dd07ee1918afa83f3320c27884ef03f60be40fc8bf91a7a34ec6838aeb05a2022461481af1242293a5fccc8303f607e427884ef05f2001425c84bb17f22bac6148ce5054e0aac5eb825904b62bec1688d2b0e8a04dc0ee8d2298531cfc28682c3058a1e046634bf999061cfc0028d8f17f233ac0c58183031e35dc6648daf04c236d43a28db71b6219dc6144bf9990607ec6898d8f03f213c439f8005097212ec6568db3037a1fb43f98801103a346c6da87451b6e36c46c98c2919ca33bc15381dd17f1364e32186770cfa36bc6d68d718822445a68dcd1b19ca332413182570336066463c8d5f1ac603a41698271047d346e25c84bb04c2096c1538cee995b363c002850f097212ec63d914f0b3636c40bd87451b6a0984a1541f9995a07e40f78d12995b34f41028d0683f707ec39f850d195a346c16194309a37320c656800509e212e425d8ce5054e07445fc4cad9906001427884ef195a33940e88cef026e096467dc2f715d52f4e0d281a717a533be69e8d770316068c0d28d1a995b07ec641873f0a1a33bc3c0835b19f632b268dcd6319d533ee0fd873f190630a400284f109de097c12a826305ee22f46008c8b0cee33ec5758d3d03063322677c00509e213bc164871319de097c12a8c0105ee22f2677cc05195907ee64180af000a31fc6728c7b03f6331c68d8d58998f0b0c6748cc7138933a627884ef22fd331e4e382fd1b4d320e39f80050a1a33bc19b8bfd1b260b14145878118fe320c6818d5903063352645ccc71a76060c6744c8399de2ff419b8d930e7e1434162878118fe0cd412382cd04e2073c6418cd504c635c46f48c8b10f205840a751959a0633540c48ddc9b2733bc5fe8335066e091c39f80050a1a364c602919504ce09ac63f81cb0f02326438681a51955465619b8335048e12ec25c82a917fa05540dd873f000a12dc28684a9232a339413481cf25aa05bc3c086890d0a1b4c36186d127362fbc1ec817725ba4c6698c81a9033a333298ccbe5033e2efa96ec04500f94b560028337066a091c60284bb09720aa466a819f033a36fa8cac1550e7e13bc25c850d0952059463f82650f024b3c6ec871c9bdb099c0e881369b2733bc6028c9c99df33bc1a78d9306aa32726c9c0051b2606940d1818b19de0d546df8c909bcb0a546b14cfb99f61d146804dd98b2e2fba6e5c50f0cd618f26dfcbbb19c232aa6c9ccef06a650fa672d4191b26339469b8185033a37626c9d4191b9632fa677c00519de36fc6c9821b283233946e5ccc50316068c65b8ce1177d33960c18197033233946708bd29b2736fc67780051b96364a6ecd41919ba33845e54dcb800a363466a8185033a340c14a826717ea372603192469b87018c0be4d939b860d4464e8c8d033e06140ce8d929b87506465f8d370b4606140ce8d6319b936fe677800506960b0c6cfc34d1b3332646468183033606646c9cc911ac7) (ReplayFast.packedGroup 6 0x22c07282c3049607e443f81f304362bb465687fb067605840b182011132068c68685dd011206cc3f782e706020b441698d77052a357244ccbc70bba02240d987ef05ce0c0416882d317b20a545e7487f8586086c2cd817d00c62f4c6e58cf28ff707f40f781f32692166c686817d0346018c5e341f39b1207cc0d18be08f17001404580e50586092c64e81a5034636fa125c00501160394161887f02df2f5c10d816e83e737540d28d8882ff0964153816f86aa33ca072c0050116039410d850d03e62bb41a18147193903960f9816f04e205840b2816302a2022c10d81f9000a2bb40bf833517fa1fec16681b903764d241808819100203940bb8bef0d2e33a412086c70f1635b2072c17d0a9a165c01580e5047e35740d28d6882ff12e425d82a71852092c6bb81a5034636bc5ec817f1bb107ce0b7828b14d905be0f982c502dd07ce25c84bb05560aa43fd8bfc82df058427784b90a1a12ec1298261055a30145fe81d30eb61e0465a41618116086c002850d19ca05bc1618161030650ba0b0c0050116086c672816f058605842868147192105be002808b043605846458ce503f207cc0c1816f066e33ac19f889882df022c002816103e6060c10d8c8b19ca07e419d816f113313c42778ceb15d60b3417b830104ae095440c8d0118d245d42b5803d239907ce002808b02c2086c6458c7b19ca07e427884ef18ba32dc0f9816f19922bac0fd82f704ae1d5c1ad8d9883e70cdc0f9913882df086c6cf8ce482c305840bd81790b2e018c0b78ccd096f069c5df416f833606646b1416184363394161828b185233240cd81991625022e0fc84b90976022c25b8b0315de2ff43fd82a92692058469b8d890396073c0e68cc51b0a30442b385d9007247343ed889f0c023634321816e82c3022c5778bfd160612ec25c84b70ff60aa49a48155066a06ec0dc82cd03f213c40b0816302ca072c0e881d31a6635446a7889917de2a7c674489984e215342cb81770056352c07288ad047e200444c416182c2022c5778bfd160612ec25c84b70ff60aa49a48155066a06ec0dc82cd04e207e40028ce504ce09a46608cd1039e333c58a8b5b0a9a165c0bb9319199a0114456802b112a03943a1823e96b705f45f780630ae24c6258ac50d0d8e1b0c6064161960612ec25c84b701162bbc5fe87fb0552055419a81bb03720b34138800502b2067c0ce8ce504ce09a40e781cd02c24c645f48bcf1766165c2b8856700722fbc8e6869718110586031804502fa15342cb802b1ba630946b480e50ace00e411f816123992c4e6d78ce117b12c0e045833715df022c53644b7811612dc577833719052bbe04584b703f20014277850d058a2bbc3c287810c86184c3ad8d4f04c2098c63d8cbf18e235442b388790bb22bee3ed889f0c012bbe0458d59096f001428784b70c7a19bc3398a6d066e2ff414581cb232912de25b8aef185236ca577c4b704762bbc3428dd5000a0cdc5fe828b039633f40c48cd095df37ac25bc4b7180a32d23c5c50f161218bc5bd44b78a1e08ec061864303f2001427784b70972143433f86850f1605540e58c0514da0cdc19a82c5051606ec3c085a10eb61b5436385570042006403c8c91191a061c5dd4a6d980a30a4652478b97fa30a46d88d131b5e313c2ad91190c0f459c0de43a5874a0c1a0bac6271631022e287808b02ea181c119835723d9181e0ba808b0586001427884ef1aa231ec1298d59069e33ec69e42498b3605ea0fdc32915e905d604582c3059205d464c835b1ab105d6287823306960d5c0618c3702ea084465241758a1e143458a862716262bbc9bc8b168117022c69d8da706ba328a045d42d067607e4002817503f6310c6728d37011635443c58d4b03522f2c03181790492341c0e98d4f0c0e22b23c5c1fb011635440028ce5285a310c0ba833b03f2165c0bd817d00c62f2c12480c9238109260de87ef05ce0c0416882d31a7a0a54699408b83f634dca168c4302ea07e4002850f0c7a4d242cd8d0702f605f45368063179606a46a58dcb01160d8414a8d3305a62d6c05d8b0283f705d4a1681f9000a143c119863d176a30e40fd8d8919a2058c1248dd503522fac100c06300f107eea168175187200140fc8bb504661e2c2cb817b14da092465d8201041207ec57d8cc905a6468c66042498b2e05f4010801b002205ec287863d02a613bc276816503b217342fa91b117de33a4124478ba85a05d461c800503f22ed428782330c7a0cec3c581d7187630fc5fb85dd19ee314c66e4c3b800a07e419d942d02ea08cc5da8c390f16076461d82110412344c1a88c949877143c27784b909522c543138b1924da1d6458b835d0b5632aa3c5ccbb0f16080261cc00503f22ed428782330c7a0cec0ac8201187230ec62c819f033a347c6b1820914da07ec57d8daf05a637946b44c599a1a1e2e3c581bc9877001428782330c7a30e42cb817b02fa29b40318c3b033a343410481fb15f635dc16991a31ab930ee5e3820903f62bec5ec82d323462f3a61ccc391b112ed628782330c7a072c0e781cd176a36246688c39833e06746ea8be199c22faa5dacbb5284232325dac50f0a1a2ed46c28c110bb2159c01c91cd0fb6227c30283fd08d235f25dac50f0a1a067c0ce8bb500c605f42cb8c251ba600e42ec8567239a1f6c44f860507fa)) (q (ReplayFast.packedGroup 6 0x36d43814dc588920dd489785149b7f10bc219839708d936de71a92a0906f142c267851708e20e5435a88369b6736cc8e8474b85860cb4123836105461d2c133483790e22934437850b023a1c9c41b8db587ea1d226d9c4d524b9167623984d50b3a4d941cb91d10afa44c436488c50aad36c61d684929b5f11449ec4dad82a2099a6d4ca3b0a061b7c267851710de031471a89d306561d846cfc4e91b3302d409f4d9386464ee26c7c5f725f136361d780e29b130cac05a938709d204fa691cd2325ed36166a786609a3f4c3468f8386995b047417e8cac9b031d6c6bed3fb04d11e8e35686b5198e278a315c62b1aee1e8c32e4bc7844a1b7c3148317178d020622e84d90a1a44a498884f307de020405e4d778c564eba6bad231068d35b600880130179295626c845d14a91f7618c88d7093245323e2c11d061a1f143ee4d69845226426b1c3e7016e04ec96b84149abf1ab435a8cc714fd35466a890849abb42247ba852320ed1f7608e830d0fb935467b8852320e5353e45388a91c6a210c3b08d4b89c24c3a6a3c6f1073a450a46bc6df06320d243ee881f09d2235a187c30f24d6304269ecf671a77417c291905a9a6f413c29190569a67037c3d88d2f818a38d409f84e9258131762698c5c9a57100c83542a5854a1d22693d09d20760b4c8464d238156347e08181389a37048405481349a270dbc23a84c29a1b15042a485d09a0f0dd42d790e89a07055c0a982a89a0313f409a4cfd87c20f6c67dc57314a533de02f8cf3808601f2677c11f02ae09442aa91309893312462384c28e0711c4283879a8dfb1bf424b870299d71b7c674c6270eca48049d74ce58a0e132c2d48375252e1c0a66ec11d26352176265885c99b309bc13386a504a11e4636f83190f21334609181070265333e26c845d0a4d3336285837523bd33263568cc789a6331608391d09983141c9c24cbf8b5616a44cd4c3786e630da65dc1531bb130760cd8c1c996f1b7c9054bdd82222f72523c4c9148d32c6264926e995b0c548e44bfb8bd22fea527c32b149d2a361958a8c995715c48cb4ca5833e505a64ec6e722c13256280928c991b15849f74c8ba72a28da304c2c90c11320e0889208872b131c955436b86d60e52244c57d091131fe3928dfe98f716449f64833858620ca0afc14902bd1236269848c98231cb418792c0902b1cdc8ff42e185c2205440987cd11b6304263cc431085e0e7c9e348bb88e622ea638c4ff084f02642134c6984de099c35286da98bf0db462ec1070919104e396841298b30bf49d34c53a38e0cf419f8f64989f1dcc9f14c438eda30fe367875c987716ac87f4c39814204e261bc4d30915217635a885c9867041c36b93069853143c4b84c25a1de41c432490f0982f18e42194c018c4e18bc49e48939c6230044498fdd033238da608c11d181b0c8c4474c09894604f2175c2eb09fd30160e181e092e30dc423a896982461cdc27f496786464c2221fc43517fa10fc21c844912d110fe4b8843f12cd30067188e471fda061c80d4bfd86da0dbc9ad4bfb839e18625fbc7a905f52fbe0ec875c9147024c4514beb87c60bda42ec50910ba12125f4c45325392f9622f9132891312241c54be18d9a47722f5c5910bd6155a562c0b7016a2b125ecc4cf251d2f5e05b814097a7013c5e7c57914a52a4e5498a8f0d6a2a524a0c627016e317a25dc6730c7912de4a089430aad023604680051361023619d808d097612dc5fd4bbb82ae055417d47a981261ea25dac5f50aad22160a588848a6b1a6c29a460f8a1a1c4c3c2408d811a0cec25bc005046902365da860f177612dc04682c51a2e07e43898d58896f02343078bbb096e0cec286942f03324d5c0fc871317e90236307808d06762f0c254c247059507e625481f8978713c42778b1505ed2eee04684b7000a13c4277804d04a61e3499882fa8c1f12dc002860f008601345e189908c1f00145da8bbb0c1e2ed4162808d067613c427787131802094c5764bc786921f543b2460f800a264404684b7067613c4277850d178e1e143c0860f180219dc3ad825705f62f2e04980ac8c1f094c12f82610c1d2f1e00289911777340c6ac8183031a063c66a8bf510fe3772046c33b066a02320e3c155038e1544015460f800a13bc3ad826d0c1e1e32046c33b177602325dfc04d27d52eee19d8c28976b00144c84b7b8aea2d6e026878c962b0a2c19b4b138bba06c2581c59702f52bbe34d824495db0cdc17b4a6d83362642390c7210fb522662cb828b02f512de25d84b690ff15d43fdc0470f191e2e123833689770cec60244b98a92186225bc4f1026912a62548be503323332254c19b096d0c061ea807c84972064400824083f72f5c64c41f9997e2f2c0d08d4a83e702dc61b417f86520c640b7c323164d05868eb91cc81cb165c03181808117176c0d94005800a022c10f80e503f60cdc00281f9011605840f9817f02dd07ee00281f90116058407281f3043613c42778cef15d607ec17b82f904b6074c3ad41f382fe13c427784a904a6098412f91d103e60bdc5758ceb1b6a31e46af818d031e1a6c0748bd91b5e50046d4803f08fe15a429a417f82f605e42cb806317a6094c0bf81f398660cda0bfc4f109de0bdc5758c1681cb0584045821b000a13c4072878b03e6074409b82c3097212ec0bf41f3800a) (q (ReplayFast.packedGroup 6 0x81c4e24cb7932e264c191862921b92d6e0568043132216ac804819d1cf52c6e8518f19213a4294856903b1fe600fc2d582d12342442a35dc57f03ae2d6a28ec145240a2fc4099811706431c9451a89f913a636d436f88db0641070e0a286f50e7e04cc09084fb09ee045c09c8bf1108e481419d836706be0c2c35d85fb24fa070c0a8825b0afe01343c686db03a2152c2a785550d2e1a848988b1b0a3a32dc2d582b5212a430c8218d2785a6276265bc9a10e4a44ca28ec50d15aa18e4154915100de130c21984d90a3a2e1487a8c250c9a41ca58dcf19213a423469380e9227609120e1c73f0dea31a429f8541038618e478e87a10b5640240cb907a8f4307844c846bb828a0d7c1858133022e2fc439292a123be28d200ac00517e21cfc19d83790bf61aec65b8b1b06b60d341ab8f132212432c84490e30c363624161801503ba074c75c87a1208d00568658f1f202209b401e8015059a44e200ac251003a005403c8e810332268a58dccb706760de42fd800517e2142c39f920b163609bc7188f5f83b2186a58dc36104de2c6c718cf1322112c6e39f86f50c36074c2bd8617280e152404a90b324ba1ad437c915f163641fc0f89044996f1aec19d83790bf600149ca8bf10e7e1bd435688471c620abc1ad835724fa4214880864d196d38c637a80050e7e2fc442386ad0d760cec1bc85fb0a16482c7af835121be3e64718928c9f331bd439f88470d5a49aa7afd25d06c13c7682990ad0c9a42c235dc33b06f217ec0028bf124463c747898fd11e263c747e48139069e0d647898f1d0e7e186c5e981d503ba1aea789c6b514651aee7cc8fa71e6a3c4c7d88f751ebe00f42b693e90d753c7639f86f5108e48247e54d23839a2f2a539c57d117b013c52948479b12471a002c005028a134c9f1859f23a2123490284350d5a0dcc2be884706b204e409980a127824b9409083c9078e02b478e86ad17e21c9469185f7058636c40f08a73117a224a539ca73185e2a0a423c4d323a212342be83730d5a05142cf84350e7e317c902850d08e62fc414c8139026602849e092e509f613f408f8121199e02b436488b3108e3c762fd87251a4522ce1af81d7039a18f413385f502ae22cc1284847814212341b9830b0a1628b442888472541348e285840d24e21d2214cc57d0c36362430b8553027204cc691921903ba4b9408f835f04ce0e6c128829785320a5c261400597e20cec1bc85fb241648c40028f1d218e425c166920506ae42146d8900f007a44e617f881922ea44e284bc33b06f217ec9058bf12462001486386f51f960d3486f909724222a6c2e99100a12f095c8e09096800b1cfc6f686170bca17a42f38549280e186c23986f5000a025427f8db124de0d5c09581dea4df04e490c926e9b6309846d8526f9f9e3ddc3268fc4a463482c19d83790bf62fc42858db30d5a1b64911923124d61d2c937835121be4a3619489e4a4df4214936c22713a149ae2fd850b24ba465486f525d8616489266ec72719ba4c72918c4730e7e186c30b80050bce179427f8123232a48966db88cd257542ce82b90b30c9a42ba911d20b06760de42fd8bf10e7e0d9c09c8fcb2433076c30d520b97e2482639f86f50ef9470616789f6a27308b40ad4ded8aee15e42494d898a86153c30b4bf18676190c1bc81450ef64b8c9bd93e30266045c6c482af00fe37b43708ccd227208cc1b2830b072b142c1ca86b51452284c3aa872507ce01d446d8bf10f350e5608886e12756142c37f88bf118203142dd8143016e0e5289cc33b0c860de40a292e30ef64f8c09981171b120abc89c8dec999b4eac4d08ccd133544e69d5913922cf1ad44dc4d5f82221b849498d5ea2731b8437f9139117d37b619d864306f205143bd92e30a564f8c09c8133022e362416180a1275610d49bd87a313c6277495389e09b130d9c1b1823306161c9495088db1b6a26e21caca29241e28421bcc37926f20e52446c6ad19290e568e08379a2ce140c1bc845111190de61ca9167099e37b41bc86df0a06145c43780c5265e275c2288d88a3db0a9437f4379820e1b7c267837923fa0cac4e75167872a2794079916713ee041c9979395146628fc283921f10aa38d48b092a0a3bf36d446d519586460cac57f4395a32a0e548e0cda92382477c51f87710e6e1d6430989baa3bf044437091c9a79627426d8d2111b61471e2bb86da8f931f2499b51c1985e27da8d3c21f13a1468e1a68f9aa32b0e548ca89e4a32f02d446151959c6245fe4fb91678dbe230c05a89d0a2c30cac4e8514fa40a27f26f0c843080d0e561ca8de0a27338d43aa51339b6a236c95050e9864643a2446c4cf111944be1198360a1ff21f441e91e9132d43c63058556a1df0cac4e2501b823e044a446c51510de031436f888c9bc3406c6f050e9a5824a8439689fca03738c46f6c4511bd93f7619192189bdb1b7c26785030a2a21bc0628dec9c630b0c1968de905860cb46f24dffa67227f26f6d3391b1227126f4c123048e37b41794de58246091c1798267026e024c02680ac9bc31b7c2288503099e145c43780c5111b36244e143798d6a0de241bc72d08a24e1a1cac4cf0a064bd21bcc725099e140c28b8395106e223443883790b7636d490f8119234d37660a392049bab15e49cd4dcb80c601f26daca4d0b76142c26586b50902) (ReplayFast.packedGroup 6 0x48c90293cf04aa2bc27ccc5410a92173278fc33b06f2114c4e8926d065649042d589a29e3b190c05a82270c520cac76d90612762419a78cc3d50ba53c4e08f82509647089c5914e7ba7e609a218fc08f017909fe13f86ad198e0c7a661c5410a861cf218fc27f0d5a0c7c66191231cf50c7e789827f0d5a0c7c1ab8298863f3c4c13f86ad19860c7c3ae8b5b86b60a6218fc00506760de4789827f16ce2d6c1ad834d063e2c8a661c0051e2609fc3568cc306b628fc3ab84fd020e37b624992111bda4c52789ce7b186609fc35681071e0f124c90881391bda4b9273dc005147d330e13f8b5b8d5a0a660838db284ff001413f814519a20a6258dc5a9198512360bc817b00da0b7214cc10709a60a640a293e30a521dec521859f086a474424681390afa4f041c48ccf0586453c4f58a3106362c6a459c4d323a24a64246429996b6041c0a293e306a61dec269852918be143423991d1091a04e4099857d05324f0497284fb09fa047c0908ccf25961b244594e31820e04e25adc10709a6051429493e30ef6290c2cf843523a212342be835f02720c2c9728ccf14622c6e05b8cea95fb0f2488f838884ff041c13f4af18e6e0bec17b87a9069e1d6254dc64921552a6604e81c8908f0e6c45d46b382a205540ef44098812137c206427f84fe00143598a3f0dae30cc1ad875c8d67001413f833b06f2190c37a8ded147e1b5c95e84931536174c972910506b604e213fc00504fe28fa190c6df232d09fe36b8db2802b12b425782a8800b00144238b5b1c6200540a28afd024604d402582cd0d661ad419085fb06762a6412f8255058609fc1798bcb039a4e0483290b51ffe0bfc40c917502ba08844e7427f855e09fa54cc2af0c861cfc30d81d504aa0bcc13fc30b069e2b349b984c5153100560a28afd0d6a1ab41908015118e2c6c9424015828a2bf40918135059a1ad435683210c861cfc19d861b243207748fa835f061609a411e82e916361ad436f8015254216ac46e8af1100e044413f4af195e2114c661c227248100562fd850b0e4a4a8446d8843149a1d3417f881922ea187c661845300292bf61908afd05861ad42fd89a113c6114c11685ab0eaa48fc3304afd86421ad457e821b134227d44e784530b560c8c9204afd828a0d7c18586b50bf64a8446f88ab1342114c11685ab0cc12a6636f92a111ba21f48fc87010b562a62469cccd0af213fc39d861690bb0f1c8e24847800a0c842fd850b16b638c44238e7b15fa05147e48123026a0abc32180f30e7e186c0ea8f070e4621743a488d310fa1bf42d589a09e0f095417d4afd8a1603cc19085fb15f939ee4238145064217ec7e4850b0642190c2fd814501e61cfc7838123026a486473d4f078bf6142c57ed22506462bf2423c1450642190c39f86f50f3a211c93e82650bf603cc7d78f311f7e16a42d58a6f0e4a217275cc4cb243d39ee92e835e95fb215c912832b15f938c65ad8005064203cc2fd872510ba28ca6c4d0532162193c8544d85816a089c06f4ccd8af2179c30b4b5b820e0012537c0410ada0df48e987d92215153e2f48616872b152430b43218642041c1ca82af01e6153a3d1c5e903910e5619d8379028a1dec971937b00fe0e5411980c30a3b388c9ea8f76872b0cec1bc81450ef62b34253852b086a4b8c083832126f60abc28e850d1fa21ad408182c30dbe0e540918135015a024439187a31452284c95489ce872b1ad436f807f0f4633344fa8329023a0e52190c321020e0cec1bc814514de357c451851d01e6142c4638b5a86430cec1bc814514de357c08383209abf1dec5f8c23306cd29be53789bc918f0cb48fa8247118d29be28e833b06f205143bd937b0a560d9c340868714de2fc437c90c518771d148804bf181862b147834b1b93420ad44f1451d820e098c12e833b06f20514079850b0a3a228c4de8321024604d458d8b5b946a279c9c1921e96370cb48fa81cd05e5153e36f937514690c864fc811d0641147637a873f020e098c081854f06760de40a2877b26f614ac5668367094e08cc340851d106629bc4c882b5135929be0618ac51dcd1476061879d0e7e29bc28e8ac51e023a2c2018ef694df1a8c39e451d8a1a4b2a0e1c0b70829005628680a1025a48ac2054005800a00540e1851d0e7e2fc40a29205027204cc08f8b1b0586142c2fd8a6f1876028437a8b5b0d6a1b7c6af85d309b2333c293843514521c949e64d5f8d6a0b0c0a28fcb069e278c4d083290b56436a5adc2af22122d6c1ac822d210530ee6c481dd27ed29be39f861b05860abc0a281330242047c08b8139240a1bd40568011009a010c13682510a86152c2e681811f9630ec1ac86b51126357c5374c3b98762d6a65bc05f00f12c6e0a281390bf609bc39f8bf11636028465b81d706be0c2c7e486b513421b7c2d58453045a361265bd1670bf63f2228ec015000a147258dc1dd0c35070e00a8145000a2fc4285873f0dea1ab44238133022e070c157927d163617ec0a28b5b0b563efa5adc6df0e4a47b426589a08a9f15042a786da96370abc45187250dbe1bfc4608db51469228e2658a34838700540a286f5000a1cfc09c8a7317e2211c0e1927d0d7631a428e853f0a8215642fd88a306a63f2a451c1450272481445185fb0266048419d8b1b16b64fe465b85ab2186436c82190fd05a2)))) (q (q (ReplayFast.packedGroup 6 0xc8426c850b06321e4415b86df0e4a2b9c46d88dd0b7621f445486fb108e1eca454c6df0932132c88e89ce908f0dcc45447918dbe2b9c46e88e310fa209c37f834909962342315c4cb0c55020666480808db302dc1f3831915ce237c470884f0f9a351c2508140822717cc1f940818102167426c8c5f26ca142c190850d0f22331c62e81070db21b241b9884705660adc4cb8123026e028457388db1086214448389e1022626da428c43d10a123f611180de908f142c4238123026e02843928ae711b6237447088e3108621f43e6882711f9211e3c889f307ce02dc36f8ae711ba237c43e884f0dfe12546a347918a161e42040ccc90b3a117496386f50efe167426c8c5f0642142c3c88c5d020e0dcc18c872515ce236c46e88e111c6210c43e87cd104e211c0918137014223f41579163020e091c6d6808091fb0c6436f86ff06921264910814109ce034c2034847908e23e615b8996908f0d2411189c48103041c0918137198e1b2426c86d908e6143404084c10de2211c1f184fe8f230bf43c847b38b462f922cec3210b3a4eac3d98a1311f223f4315c6b50a161b7c18c87250c561e4457388db11ba16ec6da887d1d72120408c811b0dfe00fc07a840307f20d0c3dc8d330f1302cc3c44c379c6a2b9e18c92a08f671ecc47ac6b506324a84471882711ea0adc4d048f58692234611189ce8f6711349d5850b0f661b7c18c92a10f22236c46e88df0b7621f441e87b523d21bfc37d83431152100c6c648a98902268224dc0b707ce142c08e830d0e4e04fc24d87c7093a1e6a2cec50b0642167418c92a111b6293466390a90d5a464c4f7459d864233242ce90a9089a134418c92a121fe23723d9c50b0c570c64912459d889a142c39382fd061a134436f8c110f222b9c94588dd0d5a1be4250883d186d0c865068321141217ec3158a0d064228246b190df140a13642fd84530a160e5c22e88d113da048c4e380b5044e23d42ce88430b76102c86d8eb88b3b1ecc45480e10b3a198247ac4e709ca23d46da862111522fa2468c6b508e217ec28588d119ba22a447a8621105e2fa286fca0d064228242fd90df0c57280c05b862b138d437e1908d630dea11743bf92c691eb0f941f38a0308ba4c42417c227138d0c864e38a0d1ac61c9436f846309b20c844f6850b016a0cac88e8bdd2542042c24c84a113b6236c46e88df11c216ec43e884f0f9a04fc2738d4714060e5c47a8a050d6a120441786fa91eb23d44d84d47887a105247ac47309b2048c47a88f71a8e49dc3778247020e1b6486f4d639ac628328a7c44d07ce4ada6b1c32113da271c4ff84d10a161b7c392832b0ec2236c2dd90a91ac62812854c12321510c8619089c6a2730cac4e34287850e130a899c4d323a1447e26c839708ba0f6a871c4e31bc337843d9484787da351c2ab41138152091c0898ad50056211c37890df8aae06ec89b4c37986e0eca86ec76f2759436e0799300a1871ec407050b59e0a3be42918ecc8c57114c113862aa167148c8ee459d8b4648da040c10726ca11cc26c92770102045456a8635011e1672858c1b903c932c628385a9270a32c42dd849f118247e2856c0b5044e1ec406f50ab8e6e048c1238bf6a153041c85450958246143484a878aa15304dc459c4d3278222ca852c45d072e13649a58a54a14715e42b783d8957708bc55d509d81522b5284bc0af0c4244a2846cb8f01bd358e35a920e89370f9c05b843d1ac604ec24d90678f361f1a5e3c005140e45fc8468a3f137640ec519850720ce281c81d8a331bb203cc9ca89d10dbe2f1c9738a3b0d5a184c8915095a2aa0bd2846d17f000a281c81d9083a72a420c51947938f261efc07a50838d6a1b7c18c92a111ba21f437f9067856e268a832c3e70e05414e8298b1f0456298a829c21d044a2ad2823c1070db131a6137857718d141163d4878b85f61e2c17c504389f604da81dc14719a11b6636c91d090c71cb44318c10a01f18fc54c812109fd402627e81369f5b0b740c043958a7e0e5260bc54d06de15441b88c16948f01d422685af148d3c7e0eb8b7a9cdf10cc338842c9a0f023c13f48d1823a1c9c6da438f839e186a13fc05f01790016002827f1e3e23441c78773028a14a426c86430dea32fc4144ceba482273a1c7c00504fe3c7c4688145071e333c5188453016e33ac19589d6871f001413f8f1f1472234432181450dea286c2d483751a3e174c7d6414386ea112c2d484cb023a1cb496088db11ba237c4708703107a22ac3e683e507660ee41c784a12372050a578c5ab1f5d23460a286f511a22bc4294877309b23ffc6838773028a14a426c852b098a4dec340875d0eb21ab439184fd0e6e04cc07986df04c60d8c185900f2582236c46e85bb10fa4e4c37d85af14252bc60a28a430ef64b8c2958a1b135201fc34385af00ea39f2468c1450dea234429487731f620d9426284d9055e2bc41858fff1cde341e51a8d07142d39be7ff937b00fe403c73789ef142640245084e6f8b5e01d47d78e6f20230dd44fa500f9342265c4cf900988e2141c80448d1828a290c51c877b25c64dec2958a1b146210d41f380b707221054426883d11a226a2683c9a50ba6341a804c11d0e5a0f9c43192c09fff3f4c1c24fb1828a1dcc1b34faf8dbe1cb4191926295e3048c39b8af106b60d3499591dc95e3) (ReplayFast.packedGroup 6 0x27c229ec4cf103e209471a91bf0a7908ae11585ab0fb928c60028a0e945306344984341867a0d047b349198212484248bcc531f21241e0ab815505e5235e7e98a529163041c36b8f07186522be1c884370769214e0889232891715e42bb848a8277214c3e7813a91474a8445888a2871b13ec09a406b80d60e32420c6c9259d1e7e02f802a8b3b132c9ae4411985e27aa187c8af061e317420888af061e29dc19d86f505960cdc3cf441188220c3c18c86df115e08a41a488d70fba207c08885af1c6a2cbc3b28907166e18bc57a453da7324b02208c30f06760c6437a8781178d0c3e457884114520c6436f88af06920c3c46b859d0fba207c4128499021a157471a8d2f237e4b043b284e10e561ca428b85870c4202bc1388a3f135227f448b89190b5616bc123853d1486286c4018463225208fc7be8411146128a64578a2898bb0adc1598a76988f32348e791da945328a44d44bc7866e3ea258cc04d08192a5e40f920294f702dc58c4a29843a275a475d08d027d22be19d86f511d61e0457388e1237e22bc5148cd1210528a657388e1237e22bc4fb8a0585fa3e6a4f0c22301c1276e6688a3492cf209c1a348f583720bea475c8eb15ce236c526851111ea142435a9193121300144f848f591d62b9c47087cd0a2223d4468859f08c200144f88a1d120b04744b348f58a220cec37a877f27c62342475c8eb0a22334446848eb95ce236c2dd850924363ae2468c005143d23062b691cc812302441f948bf886e463a457c4cf250d228e2848eb890c7218c5c485af1545218e2d585a9152d217e22b92f290b720743ed48518a0a2136267937e90973ddc71181991e6d20fe15b8229069120e626782b326cd05be194816e8b3b0c642ce482194f616ac5a647c5a46a217a3c9cd7b1a6a034c623462b9d4639240648ee08b3b1b7c46b84990f21134608888d6893b02dc1f3859c881b07445e544078f3a47721dcc0b5065634ba1d9c57907090c8628591928103048c09b4005800a02045e34143816a2132040c905028602041d983b9080e103415782b3056e1b7c18c9147093a114c19089970e6e18ac26889e113c6241c46084cb117e229c2d186fb0cc21ab42fb912289a31cdc09186df048e0bec0d68d810d5a1e4c26889cc8f271b7c48388c1117e168c37d84cb19d518ae39b812313ba091c17d89c9035a134605a86290eca085e4678216893b1b7c50b88a313f228d44e989e702461cdc28380b5048e34bc17d88bf10aa360435686fb090a168c07988c1026e28b4050843d1a65103636f83190c561e4c229822f0fba235c1a485a70b4a0434087881f104238d4697884325821d9405884e109ca1cac3948645080a102c1b4803b11d64962203c081028624141d983b9248627bc39b90dd13650ee61dc8407056e1b7c94588c3093a02d405b89a10a0e272420689cc880f451c18743b9a4861b7c42588c2876724140a1808109a211341d984070f8a048c39b86df063220e4283837511ea274c11785a911a2216c356875b0bee19844578d4f107e03241dc4839946a08bc2d48cea8f8b11344fc8319045e16a492089c4880f0ecc2268905028602043e28461080e048c39b90dd063226e441c89b68f8b1dbc6e788510f89101e4fa88f311e227cc36f84068f8b0e8448489f4876711342688905028604744ed87c518224a2c46d88dd11be127425085bb107a22ac5028a35045e16a433083b307ea0ffc4314a0589a2141c1ba84810df20eca3e2c44d09a21f1451a86df18224a2c18783751186237425080cf25c11f1611785a90f89276e0a1830d059a11341d0890501021dbc4ed8fff140a0cd48684a0586ea211451449db8ede0c341668461066a4362426c0b71399212e05a89c8908b1b7c97447938c56274a203c507099611c421e83e707220dd48a7884b109a210c2dd84a5080e4e14086810f014a028c3c941438286280c21e80b70dbe020442289ff2486282489c8ce8908b050c501843d016e0f9c36f808109a20e448a7884d10fa230c4f68737108a282431385a919ba4a8a422d0dd1361050e0408c5d1412114c4828a0508e2141c0a189ff081a27b439b88c10b46211448388a7199123061cb845d09b242941ec857d21461d6a206c6df023a0c8c39688c3258202bc46d912507ca1e6a0a1c905140a141c0408c5d1412114c36f86f5074216a41ba89b1028627b465882af081a216c356915b070e42cc2e990e490b7132c909484586160ca491489da881b1cdc1ba8507099648149e780f301424e1442d85bb108a23042068cdd9b1e1bea658c12306ea141c2658cb119ca47e407986ad118204dc891884325a1050e19181429993197c4e34c5da4861dbc23089ff258e1134502890986ea3ffc87349078dbe38d469790970ec92416964808090a31cdc86e90948f67136422e85248643114c05b8ce881030c8404087b310830adc4d44839816e34bc4208839087a141c265839106ea23441da80d510a123d618c8223016a234669788550a0e132c226938521b634ca3d9c32101021eca454c4e309c204fc423d11b25811ece4eb862b8632088c05a83491a5e207a2cec14125ae351a040c321010223d404083210b3a18aa36cc5ab0df9167636c859d09b21bd422e877f0a491e468a586fe8db3020419087910c571b6448289090c5628a23c8c59d0102)) (q (ReplayFast.packedGroup 6 0x425a629c7970fe1245e368856f0e31219e1b488668683245c62983411f05294652888a0a4fb0f5403f4bb588ea11dc27984f5176946be2b491aea4e315cc1c5526f87f20eac1bd526ba312220a8d7c47f117246bc35f5263850a05ea0e0c4af052207027abd25f1f220b3c16d8f56a4bf0b3c1698f58a4bb176c0da525b87ae49d20e0c1c1030201b42615243a2ee4732910c3cf24412aa6554910aa483006c9a95237819a3a3a91acf771da2032c74c52338036004c03c52318c8e2fe2917c6a10d4e09b2915c29301c948a61eb807e87a31c541e885d2a44b15ac01e910a848709d41215223830a442a3f2c7e50fe6001e0b88007036548862b985d0a43f1dec9bd5201a402502270bc47b06ea347c70b521b820602ac09b4a978632367c54b521581d203d2909c18703324072905ce61075e42f2904c027003202b2901c025002e02b28ffc4dd09b611b28fcc64d0ca6441a04ac395012947c62d58a7ea3db07843ad91230e6a07228f4c4cf27c9477e888918fa7ce037a859d0b3231d090e8cd87430fd614e412150f3a1e641fc3259078a1e7193c32690f2a3b3025c0e451c580ea11340df4bf782462fdc9e751c182d608628ddc4db0a4946e6215842f073e02f28d0c19b2819465e02e81f502e1463e7918f27034a3cba859d0b30336065c7c550b39ede067c7b242818dce0a02846c7370eb103de8dd80f68ecf0c5c99a441988a24c1464144178832105c24f92cc827711146b1886f216604ea250c141027e128425184e709d2106c9008766892b423424a886f1b01459e0a28acca2bf00bc2ad840322ab0ebc1bd514b85ca18fa89cc827107e2642897c2cd06711bfe37f826aa24b1dc4897510d823a0c3409f4db5863236d287fcc0d10dd425e08e872d24be146a6dace35018a425a6c0c141027e12646c04d63909203146da44df84524d3a24ac7cb1ac6213c24a84188277146428d84df027543be2828518838735ec43781c2a1d3007c01280bc9aef10ec6bb4cef824633ba213c4fb084d4396263938e86f3131c1bc50df8dde4c0a660c4c91981435e18c8a8c995719ac6554a998be62a6241dc4c9107524ae0a6892a98b3142c62c46cd89ae1b326cfc32b1b3d1e2605887888d9b1db436691e6a1ab126424b922e981b047471a80c50e5a303258bc0b7016a2c5a84ad0d721aa191486950838b360a0a6cfc0c51b3e420a0e1c0b7088a425428d84e309be125409f92d70385436e04b91728277126409d50b389c6146209dc0b70276105a4b3c96710f540469279010a1470c648865097827e0504274912aa12b111428c8d7b10dd42362228d7a9813031471a87630eca13a460448258632207c41291d91c6a46fc9cc912aa10738d4062832b2256454a80dd11d13a54046437851897c31db45f04fdd8b821c7a3a6c7250e993a2674480d51db93ae61958eb89e3b0ac41a44de9858a37a2783c6ad11913ae639294091bda238424c91bf250d37b6a0488e101764ac25d5c5050a022eaa6f4c6ed04d21c6438d8575095e13748f782a89bcb0caca044dad8042009c1b780bd085935ee42480c5016e050409f84a12505352e15b899c99d7166437948fd816a23f2674c44f1a95325623f906a911b048c08386d71bda448a2e2c5c5111930de0648e6896b712bc15648a986564a82446c5bf0aad205623a93508f77116c6c246ffa6aa099a32cc5a90cb1169e0ab8dac8b4b116c28d43b9853247ca1bcc50109010dae2679287186e21ba14cc51106760a6432183790dbe4de44ef836b144e4cbc4f888c3016a272a1b5c51106760de49bc89df0dbe133c282928723fa4ce4438830b13e216ec16183b906d6287c079921e87730cb4161810706d737a46f24299899e0a644e980b506560ee443788a90a2d0a6626786f50a220a64091836b0e7e1414943877d10de21c44398e350b76293443e85a5242a1ad42d3810719d1169e9bc89e28b4b1d2c0798107243e45744e7436b85321bd44468ceb06d6205436b8b5a86d70a6437a888d099e116c28d887310fa21c42dd886f0dbe0cec75c86ff0df616a42d585a50b4e3c1c9bc850313c60ae42388c950902202c406803f0f7603d4004811901ce35ec1b588609e0f116c19d84cf26f2278c15c8501192a1204406803f105a0dea75cc6f505322234675845b0a221ab48ee835506ba4de478e89c299d74de44f5488d8a220cb4997824705861df417982a30e960d8422d918701e6041c134888d147133a637a85110e7e1df43568ded242211b422d90c10e8a43da14cc4cf27be4de414c86df13be140c6744299899e4f7c28d886f1c6a0a6475c850519d50a6614c84cf27be146c4378e351e0d0a6636b82989e0f3c1c2808cea9e0f3f744fa4ceb899e146c4378e3519d64ce48774eb9a1d227f26dac0b725e1364e07f901a85330b0c14c4d47823a351a6c7c50f280636326bdc4450a06145443780c5109235ea6c6c55707c647c26c0c4e30a2935ee1f380b725f5358e3e580c5109e21bc9ed4d47816a4cfa699c107010134be36b810723fe1d7427e8dec99d7133c36f87651b2618a44e24ce99b262762672c221248133761ce84c299934e442e64cb18b56496a62ec123177530ce79b81831ea12f1e2b3815c966f0dd4519448980a6122244dc30705ce226a597c81d0fc92bd60028aa094ef1a0c7bb47dda022) (q (ReplayFast.packedGroup 6 0xc5449a443f8a2210fa070c3e701c202e421fc0051295038605c83b901c10c4626c916681c3242c01380211209031e3138848817302e406388f6817302e43bc80e0818f02e407080c707ce0c4421f9393123510fe26d90ff12a90c46392831901c202e40638d130216242c05b8ded02821f3c471929f093e127449d40c791de0c4408880e10a1a0f9c48580c7126a25c44a18c7f11c21f345eb40c7921602ec19d80210a9a009c063890b0aa2190419b843e81c3038448748499bd625c225bc1a5033e389a24ac4951269038605c890b1d9e038422285510aaa15342a28849092a12da424c0b7088a1c940e190ef17ba125418c886f1092244c8a7893712664d8449c4913888a125449d40e19d9e008401380bf0a220f9c485836d06de252423284dd0b920f7c03980b70ed20db4a0280e10ed231944b840e1888a253453e886f10f6358c3db862101c2086c489892892930db4a02844517fa02dc77a8c5512e2252c4a6837512913b3e28884690042009c05f890b0aa2153431b80b7088a300477c4495817618bc1958494928b21bc42f413f817604fa49fc86f1c6a31fa09dc08d12e102e609d8945028a242c2a880270a9a008449f80c10c8202e49d44945827614341f3895312e215542a284130db6263c4858551004e15340108961127e030432080b90c5e088c7758f051e063b7c3bf87450cfe3bfa21fc62f064e3bc209dc90b130e04ec317893e87cf10fc1f349158d6a25f2489c6130d19241605f80b71da123fe05b8ece908b08bc1a443e787ce245236bc00512e9124e083836d0dae124a393c36d128a1b4e0838492887f2114485441389a6317a1f3c903087e23dc92f890b0a060f9c20989130592242c92f84450e4e006401087770da61c6403c85c908ca239c47f80751cf11b4e485872d0da624126e2c4c71b89497e393890e9ef73e4492f8f7aa25b3e6c7b082d31f01425e0d1819120391c9e21f8726920b0f9c08e890d0e061f1c48247278ef223da21fc43f09b61c9c617891b21fe23ba393c90b0936240a21fc90f061a242c39390972672110c21f850127711c9e3938505061a047489653b986da25fca02898ca6df4dbc7e253ad8e5a189c3b148158a1a048c40a4d138dda344a9d3c8e127331f348a953938a1a25c2689c50d09b6344a9c7c4f509de130a8bbc5d90ace18048bb9414a1e31844878481d903a1fca9c2c6ed0f094e0e2ae83af11714e060e587fa915f032c7764823819637c220ace0b1c1e0b4c7094131a61a214c098439187220dd41f388af104610529bfc99300ea27229b3c30b244d4b769438497253d059e92b8166910f052c2c78886917f237c42788be8d8f1b1c96e42398472270299bd11b25a109ee1ba906e84734d9c11c876f137e4ab43bc9337136108e69b389ab137e26f43b5877904f626c418b8238a6cf14444dac00513694cde11a933684731434321823920d2355c9698334a5ef4ae47e74bdfa5ee2f7a99ec51100090a06088933d05014d96091878aa4d330349344417888e189c18c8417016e1282463c2c3118d4d761ea846ca6b73d240cf8f20a6ab1bac2de871ea6a738fc71981831c5130e60798c38a6a30cb41b144198a0610628aac03522a94cde4c889ab043a11840618ac5266d4d3e790819b1e914d2e0cc8f209fb3066c7ec534985160922429c053070d2026429880919054d0e22f9310a67f15c436d854b8a961742736c3751cd920ee283883aa66f2644903807f248a37ea998c5e30cd21862995d1b901854c762168640a63715cc972531989860a4c7d64b9b8b1a2e6a98ac5870b6a22248cd820311092e6e2da942517354c3e4358630917300fc45c424381d2090a984c06100f12bbe0748aeea60f14343c25305809e0e249088a52804719ec011530380924c7a980c4bd0e2d4bee1d0807a8a6b11fc01f80e90a693c761148f1ca5f3184c84652f78632302220bc7cf11c61f2c42780b70c4e105a8fbd2d1223647da895c8db0f8e1cb48958a48a5e33cec79181871c194ba63b893aca5cf0c6460682fd24d14a066cf87b126850d1e11183468997132c35a86df2501336e69a8d3104ea336a970cd390e8a354a3b3c6df0ecd4b7639992cea5af1d1420452d58ee614aa1bbc37708094b4605a813f865604fa966d3910b9d463e8c78518971f36645c788fc9b330c546cc52bb8f6223f2945d205067110e6281843925154ae6210863c999315d466452b782ae054c15151558abe455229cc53902e5001e2c785dd0406001a450d19b23122e6c29b88a0a5630ee400252aba19240f41019026a553461c1af52a79ad226c2951ce8f019238328bed17d014d3fa67f4901687e717b420e83f29497173c2e686ed14954a3e9479204a20b427c7fd8185204d30ee61d9104a53b4c8c1bd483b889a0dd441d51cf8c664c423f5c0330fd6473c8855297808a32da949c5672819479e0fb863097d706e40154833865a0b248b786ed048e20cc8f3871f0da2048c2cb8beaa51f1db439b908d23ba09745fb452d8ef614b2170c72d023a0c8c17051658e4a4592945c62f07ce4ffca044c3f8c261da461f5227899e4ae28fdc76b249108ae15b822a9c571bb47154c1180de05f243bc4cf23f63042412c81f104a21dc71a8497244d4a163b49248a507136c87fc76b23791c6e3ab87190e36164c9335097a1fe) (ReplayFast.packedGroup 6 0xf241c34d8180120124689cbc5195f032406a8c3d1926009468247df8fb621b43ec87a7030a11cc0278caf1a321f7c68e940124e22f141d0803300b601da657c04f08e6217468e8a73070e163469483a10df216da3efc47317a63484027858d0ca216d42d983a10df24c2c69445398a7206142398d128013061423980090fbe1f4c6578d138ada159c68a8d2117a6507c6014caf80121f7c3e98539a44600f401c8c6b0a5f300c13bc12f192500266888277030a11cc00487430fa214e48ed81731a3a14bc911804100663454a008bc48a730614239800100b6488c9488bc50ada3474a008d148013343c688827709660abc25a81690556061427b84f508ee11e417c82511a120b3c11f8241001214e263fc35d1a591e7e021847508f2023c3cf4b8588ce2e1468c4c558b1e3504597863098530ec4a0747c582ca09a2012c0c3004a1f146b68351028e32dc52a48a389e646423c8c4031b7100961a88337114625441a880c31b0232bc29185211c4e42a4614867f0ce61e4427c82ed280646e4012808f07c636c411a47919146048c6148673048e25446b680c30a1e0d4410d830b18aa2eec3c5842b012e4d040e584f315aa130c36e828f04d21ab43c88a0b1432275451289a7089a344a3c8d3ab18fe1e449588d4a9c4f228c1a88775047537b629f85410c7137ae1fe8dbc9b8b023c8b94b8988ae116c5c44db182ca079a6d6c47309fd228e06188a306a208ec23081469b030d4419a4419898e10626b1c4c9241d357e146828f271d344e03a8bd691470d4445181472376282c451835118ff4ac45004b8788a6116c5c348a386a2030c19a83371146051c29284ab095a12bc12382a922e60264a11842a96ff2dfc75790e707fa43aa62ac50f0962109427f4b7f96fe43dc1fd8eb496ff0fe42018eb091470d44451814696e3025c05e48a386a208ec1a885250956129c19a8123055e1f14061850f04360c2c451862118e21c8c3ea4a47889a39aa451c68b085646dc62a47d586921f543b147c581860d44614867b0d0e1a143378c7f0e8e168c287821b061632bc96387b323760cd419b85250246129c25584ad095e131421584f907de091c3c582a905ea0734157813701e61f144518b7f25622dc2451d14d146d1f1668988a3229a28643e28cc09147282c4518b6d148e2a52689cd1316ea228c5bb4d13a29a2892657c351028d2e065b68375170131fe846833498ab13e43c541b78c720a0c0db4c2986a208ea60bc01b004a009c04791828fd7163c3f5430387424c7a0b6c16d0606220a498c5dd040624c2600c6ed066d24c6498830303650bae17682ea97fb1e143c1870d0eb529ee05a8a7a97af088c6cf80b521852efe28284cf1c7a4a6a4b8c461255d25564968951804e008405e493d985202e249bc93d12be089c49b493d845e088c49e4309861247324a7c08f0842506a4a5c55b0b0e22b495985b4929319d49d84825863220924a1c03f235d070626081c091cf01044734941812e09fa49dc1451abd14d62b485349273159493749358a063712499c3ed239d22e62b488b892270dc4489430f8e7e0c3a496cc170171109e2798426925707745df4113813a044a494c5ef201d24562ed892a922736b405c490d820e36c2485cf771f1e062c7a8490588a2477a47fc7b10f6a031443a8d8091df1ce486f48e78ada4ecc0af48c7889a11643014849809e2f4c9e1931e902b07bc044808a8e4f3fc40ca8fd48c6f4bc439386371e411c9e0c6818b26a51bf678b90888c83190437e8feb031e400a37ec189030641c2320d02d2032066c7ed4637832e3cfa24ec49d0c6e44840d281a31c6d18de24e8e332026069c80f449d893a18dc0c6818f1cad18de24e8e3f032a414224ec18b032606447234495a7be28ec2298a2088873edc2018faa887f159ca0a42b79f820adc324864d1f7d0ade7b886451edd0a667e78fbd0c8e3f2a0f9cfa31f4a191c7cf41c38a8649ea0d8c1f10bba0b4c0d8413b862e4592070c915131102e605c813a818f1ad437e40b981c202e40e1829919a2031c2aa80b90dea151436d81c30532242c0138021017e23fc063891b0172031c0e180e10aaa1bd42a286db0532231c35a93790e4d070e0e186d70171070e05c8511000a240a09dc0b90276070c0028958838704ec05c86d70172031c209891b0386243418c84ca83870adc473413b81721bd406385111216009c01083b9017e02dc3c08ed0818f038405c890b004e0084063813b038610fc4ae8971077202fc0f9443f8ee210fc49692b1196a25c221fc77125f10f9e39b90dc82770cec09d80e0818f15442a68637018e03844858971180232ba0e1d39301c1031e0e180e10e6e031c40a8984818f15442a68637018e038405c890b0c4e212437a930712e1070e1dc80b8818f02e414c81c30aa2153431b80c7028a2612063c0e1018e242a0e1c5510a9a038431b80b91216009c010877312e20a644c280bf128103861f3890b01c2070c22180b901c2070c21f86f5092a05143be449587ce255407081c3093a242a21fc3e703860384485843f08871dcc3b8894f12a2110c24a443f87ce242c07081c312aa10fc24ec77b129e3ae449a443f8aa20f9c07080b90dea242c2a689510efa18dc313841312aa1bd42aa8545129a1b6c35a8fcc83870f9c4a380b9121610fc4a784450386)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32e427b825104ca1aec09b4251807a34a41288009197201446948bc5096212cc253917104be1e3468a8d0b0aea347438e83df0df206a43ef4251801232e427b82511a3a2dec09b425198d6002465c91711a2a11fc01e8bc508e612c425385a3075e0f7c56c403d807a002465c825102a21e7c19e4251a52e00f61288d0b001232e427a84b3094e00f41328d29063a1fec43f853f0af6347438e8d0f0eb6348437c874504fa2af218ec009197200f41328d2904a2011c0a884f709ea13cc23a847308f2075c0ec809f1a1e1d6c690802b0e8a018c8c08cd71a42300c6858009197212cc25a8d15080609641548d0904ea2cd201ec009197213dc01e8c6b04a2342c0048cb908e612cc25387fb10fe45c429f857f1a3a3454694871d08fe1be4558827d8326370c66b4251801232e41308d2904be31ac12887fb22e215ec1298d151a42343c68487450a6909460048cb903c7097c0acc4f7007b075c09b400989ee13d40048d0b03c60c7468e803d18d6011412a8d0905f6056494b8201187a335c0c4805d191a1f448cd91db04e209f4688834b0661056601e8c6b04a2056413b81de8bf319f430b403d992600f418e8d1d0ac2078c0048d0b0bf20d5c03f83a114da335c0c4858d02b61f6c43682bb0b6929b60f180091a1601fc1ab831d0962129c100804907b24b7c11d45f983c617e461e803d063a347412881591a0a077c0cd804302b61f448cd8a650402335a532c58d232d17e60f1825102b2017c2fc8c9314ca49fc0ef4a658012342c0f1805f063a129c1ab923300fe03045f2823a910b01245e745f983c6012465b452f8ac206242c685b4863b14bc18e8c6a8a5f078c23994011a2a15b4020807f07420f548e68d190fb2474c1bd83fb0a5d0c760f1831d24fa346218ec25102b20c7468281df0bf2034c61e45f99a0e078a18ec25103c611cca008d15008215b48e687db113e1f648e980f309ee0c746838136863b10d468a84f3096230f421680cd1806076c69083f906f648c41d08d250cde2e120f1c1e31a0a0c740048d0b19260d5c0a341e3978a36045e281e3019e30f20f1cbc5043622140f18d1d0bf219b41d0831d159517e65e2821b110a078c06785f9187922165e2888501aa300a442cbc5019e30f418e88851a3a17e4514c66d276117e668e8bc5006606640ad87d1233634940fb85f8910b0664019815b019e30f43ed886d0fa2466c2b08c191a4a253c66b858d110a089c2da41e384a2056419f8a6d03c50c7618e8bc51a0a29946c041f783ee28a22fcc74719ad0c765e280091a160c742fc823a94cb29946964a6d88e60e841d783b31a2917e6253835706b22b3218ec0330c8617e4690856714da34740d0815b0fb621b469686730d12349468c8587063929b625386850d0e1492463c591118d29962918c9294c315cc1ed433f88e636e2128c33f046a09423d0c28b1a2d0cfe1288009067e342a2fcc4a70cfe17e219fc35719250cf627b813684a334141288a6d1a3909461288cd703062642128cd0f0012342c4c88199178a03941458d11067e0b0c4d840098012335c12887a10679231e23b84750ade4bba3dec3551a591e8668285390e8e30f229cc0cb019e034c6018bc51a32010c0318300867b0944682819702b21e84649833d178a094468284730a722aa41e48bd31a3203646014539867a2f141288d051a3a056468a853903be29b229cc00919ae054c3cf812f18d61ef41d083a91a3214e469647bd84a234140cb856102ba1f648e9800919ae054c23b8475183a22e46928d290b364c9a19ecd1d04a234140cb815908e6264468981df075e2f4c68a425198fe09446928d2d0ce608ea15dc643047509463108d0f09ee13d423b847918fe1ef468882f9067a389c1288d2d04e20aec53288c71a3a067c52d42bb8012335c27984b1086610ac3a386891a3a15840cf815d0fae204415d86f51926148c3c247bd8c4213cc25887bd1a5a002466b82af02b2299468e8587118e29843138aab00c6345c14a924704cd2aae0cf856108e62f1401992910fb621b42d985b50df20e841d78d29262e3452530cd1d033e2982463ca651a3a161c317862d0c52067c2b08aab0d1219fc68c8d2102ba1f6c44f886d118e16d2532c00919ae165c3428dc3178a06746268a648f7b1ef42194e378d0e1c7a63fcc7f1925389e688833d055e12cc25a8d09054e0b3c1398b269c0b1d1c0648c3c9b730e841d7930d1a29344e0048cd7183a033c692942318792aa623992b4953b341460180d517891f7e1d78a9c8a7313cc258852308ca39bc2364009801211cc29c856d0ace158468a8d211a3a2f4ca008d13180514e600487df0a721ef60128c928a7314e43de82751a1211dc138847904a2343c16687d705ce2aa23efc5390f7a09d4684847704e211e41288d0f059a1f5c17387df1553467c68247df830a14e43ef8d15008230f45548d250012381469647bd8f7a343a6d8cbc51b03036c68c47bd992614e43eb8811030a1ef415c4bfd8cde08ea3dec5390fbe345402087d1233600240c284f509e612c419d83431a0a34b40128c3d00ba2aa48ed8d251a3a19bc3de863d0bc610b42918bfc8fbf1f6c4368009030a1f7c6018d811a2611dc23994011a3a16346d88d191b720e842da85b70ca21bd437c8d2d1a4234a43a991c69b7311cc1c34db188e6) (ReplayFast.packedGroup 6 0x4da2657c0d51ec931ae1ad8f9086bb0d7482c4c69899e1b7c19591fc989b15d42bf871c986710cc05c4c2b8f1e1fb492e460985861db4367923d0c11302682f835b1ecd1826161876d0dda46f430486cf18861c6415584dd122e47ba601c32b0c523022422c5a51cea21124b3c22f12cd29b60888cd689a30acc2684a59816e35ec86144999b3e21bc96e928711c212649cc4811831238ca405c323275905d631481748893112497947cf9cc23fec0d090c48de71a84379454b8a86152a3b2c4ab095a1682390c36f06e210ac05c46418c822682355c4ab2601141e16492da8897141c6b144098d22164434a42e58aea15ec9e942a198663dda14ac2a1052a1aac65d42c188960dd420442b98e421afa13cd3910ba107ce10d80db019e3a220e1c12305f105ce0b9935b1e7d05ce0b98f8b030a3cba0b9c18903263c9a0adcc0302e60d8c11981c3065a07cc13c82b902b6047439691f714c6308453342b994b22a0405a862908b63134768415b83e609e408e815b08b631ac531415b8e7e300c0b98363038608cc19d8f9b1f7a056c7e5875d05723cdc0e5825b22590ae62b3938882b707640ed81cf1e6e3a647b0912d0072056c14a87d11ea2466c8c488a1000e4bdc768427983e6300c0b9836303860cb411982b904f2296215cc1f3023a1cb48fb899283e708cc4d241c3980605cc7c7899306c608cc0f981c313cd07ce0b981f3132608cc13cc6291f9e14ac95c827883e7264c0b9823303e631a413cc0b51da107ce60181731f1e264c1b181c38dce0c2c05a8c8306723b443e7892111c63d443b2827504063e041728f6082e70d4c6018233067605cc0ec81db039e07cc7c28f291d26507c01c87d70f7e204417382c105721bd41388279038629b46158f0c83871bd44cb879127e209740e18cae84f339dc7c8417382e607ce195899282e708cc4d2823306a609e419d8c031f0a0ae4405880d0fa63e8c7c88173086a19440f98fa11bda46d4655876d22923e9a0b9cf9f19de3e9495c8ec302e63d0c2988e15019210fc74981d71e5105ce8cd88a100ba05cc7ac8585050509e6119827919df264c31489a484f3300c1a9827114ae3e147d282491e8609e41198993134a335e9d38c9c9997116c3304cb985ba370a657cf851f421be47d3401d84ce3364099801d19dd30f63148c3c992704746354c8d9b3e18a4453865c9917073417c4c858656298a63fc45b08a22a8a3c8cf7b1eae1e441688f5498d71cb48fb4c6993ce29c422d8629189b4bdc7de4c3da47e2fa260ed3cf03b64232601c34b06b20b0c52b8fa897f32fe40ce81a31fd92fe682881991fe12f96293852b09b61dfa5f1c86f22212f1671a91bf25b90b5e2b28ad905ae18125dec6470c9e3dc25c2cabd22c60ac44f4446b80be10842354b358c8a2fe256cc56500760dea567cacf01a6036c6fc4acf9c1a034475e4acb9eda386406a8e94957b26648b189a68b9715840d0910a897314fc25c44d7810e061c498438b8ae644fc26185cb09ae0e2a558c72517b90a3614684c2955715d42e6444388863a52554cc8b272a131c51e4a9f8b1a2942530ca610ba51e467ab8f7885b742dc84782db20790dfe1bf87911b8d2a762b392430c0529b6137875318d129ae1668e4e94cb0f2495a45498a9245422eac5d51ba11f7e6428de308fe36f22eacde30df2360a2b5c3d50ba914e632485d90806180a29ac535033606645f14535977a069c66544758e8a375a220c18f14c90dfe1fd8dea867f148c3c343318ad6473218ec0d91b2909f6577837f035d09de3f6880115dd09ce3a28bd483c707c4220403d808e01e2004c00904ee0cc2004c3311a1e00f46828009197213dc27a847318d60c740f1834305fa342c129826105f634a43a28d2103ba2f4c567847f1a29078e18e873f04e6002465c8331009a343c01e8d0502a213cc23b847508e611e4258892b1a421d144d88d291a5a0594130825b0db6342c13e870d1a3a06943298a910eea02a4015806300d236c40f18e6f08c90c7613983311a1e00f468280091972054427a831d1a4214d468583431362059429c875b0eb2096c13e87df1a3a06943298a9114d6078c5e2833f151129ae01e8d051a3a194c0048cb9009a11cc25884a700c601f41d08a7307b2252c3388d248fbf32ac2cb8bb48a7300f468280091972054454a81a50316068c68e8cd7178a1e7c29c8c3c8a6b31ac0048cb904a634241308d29001214d465c431d866200244958cb884e7002465c8331125631ac0048cb904e6096c694831d0fbe345423f84f508e61d6c51c47df801232e43dec47323010c766948331001232e4687874512563482139cd0f18d60cec3de8d0b1a120c7413982cf2276053a3dec0091972094c1308d091a52343c1988009197224ac69087450a6b11cc29a91811a290cc60048cb90662011c601803d1a0a32dc0658c3c866300f454e431d99261ef4688427d9a16342401e8d05096612d466b82a904a3062c13a8a6a83c711cc25884a723020f7a0acc0a1067900f601e80091972078c128403d801232e412881d91a42343c0eb8c03007a2f1427b84f504fa34a43ad8745063a056412c8d0905f62a1c1678caf1a2105660048cb902b2094218ec00919720944685803d178a075c60181910352335c7028d1c84fb002465c825103ae13dc54f42518012)) (q (ReplayFast.packedGroup 6 0x398448a80cf1dda030c903846127a60b948dd84090ba12456863905f240e01fc7308ffb03d210fc3ec91d31f36481c03f8e61025e22cc98690bd1272430423080c311bb033c77641ffa40e01fc730864303fe1a04334867b03b6076486090c9218a3aac7fd87cf185107fe903807f0c860b3486381ff122a40f446e8e611ff61f3c0c3819d204e427c58188992349245673081cb039a1f3c75586871067035c86041ffa18e481c03f8e610c860b34419903d03fe23760eb83ad1d56245485e41ffa18e40f42ed920700fe39841668ffb03ce10fc05487d1231249740448eed03fe4dec06141ff804a45cc85b81ff204d20ce86392070246072c0e68ffb1d5604dc2b3843f0fb21f6c8e9889f106643148af90bd2152214a419d0c70d0e19bc46e90c116fe48c48644237906608dc82f8b23254d20ce56f905f228e20cc03f8e611662069c0c681a3218a409c84f85d3058a2c0a598d147106601fc730937f1f36089c0a28a9090670c444194b0781aa3aaa56fc23b0ef20c440a2815b00fe174c9e781d70f9d2ad681e905f240e3fec0ef80ab25ca42f49c587d12312467477680c325b211847308a6381b643024a5ceab01b24302496d0270bb2315246ec573263645a409b48338f66030c5828eec8c770e8423243f381923aaa108d1b71dd908160b78205042231aa199cb0f000a2c82108c3f315d20ccc2e484dd04223bb46b680c3196e4daa1f9cc6b04363e6c8b0835c86ab108431d420582de08141aa905f20a62e0c1138b0686ab08ec102c20520be252c82f833309ba08447768d6d196e39841aa90b706c23214163818d1242409a1aac30b065a0d544909097156a298c46e8a708423417c10890b706c20b1c94642119b4a369c185832d06aa123481381f50316298a102cf9b04360d5c1ae909f040a35b465b8e61190a06440d490270e8e4312102cf9b06a2241c1ab821b06ba0fcc776892d190a4a344198205042240f486481cb1ce920ce587800510662c821f9cda51b4e4b4c56f433380fe268c1998e6082df05bc1f98b4716620cd46a74a3194622862598d20700fe398458fc9ff00ea2662582c0b516092bd65108b3714292ade57a8ab68e2f2cc40028b3a87e705bc38b8779232a42dc19c9361058e427c7cd83f306b91c5e5918ae887e701fc73081a313450cce03a8a1482df0fcc58f8c6b0e2e358c941833302de42da6b1d2831ac51c5e58f8b631c4e27ec38b8a409c4f0014511871713e12d8e500800514152d4e5a9800516c92c7e5918b1e968b272c00289d4963f3e6c8ca835d24da389c58f494b968a00144a54b45973a089c587409b8bd22a6404d81c895bf186c56f90c687e70fcc11d905f16c62d141178a8d16c51d36285874c9a1703547304baf87ea1e6a5a2c31906462d125b1c335216d0fce1f98b23828a3e6a1f9cb47164617dc7cd8e3d20be2d8c5d783f31d552ebe06c80cb01aa43047768e6108da4ec41ea90c90c9a43121f9c61b1b4a369c054812b22f2330c2b784ff218a193432b90c907e643025b1cb9d16c62ebc2858c0d1a152c8e5a390c71f3638f482f8b23147608b42fd8aa085df2a641774e75a13e3fec882819d0a623982591cb23175d38f610d8e3c95bf2b7c4e04c6b828e3e6a34cc69903c52ba6510800514792b7e57485fb15bd2d1e19a8c6a90171cb483288db10152d0e5a18b470d6a2d22735c18d1fc538fe195813f0c5e4ca271ed19506b9389e113821f1569237611383251c4d0d5646e83549c6750ec1b148dd91ba0d3c8d14e2786ba3d9a1aacf83213e0d5484c4d0f86563392313c6271a1d31ae8ca90b692972eb41138b2091bb31ac85b48cb87c6252a403c8dd100e232a70bc35906ae3e6a110c22123813816119877706c135de9008d769bf317443474845856621124a5d37705f10ca6322894a85030ca4140458f8b1e479a1f9c4f307e531e63908c78966b156c59a4b8586762e1260bc013182d08263258208838312d40e045cb8066172a56cc40315b124e601a8938926715848d0485d809e2172276c45f1265109e27684269bd70e8470b4d71832a4c525fbc73717ed090e0c88242841308246b84dc7864644aa411d36d2546033c4114db98de236e2420c739108136e625e86ef258936c60658e029b0341a40658ef287db18cc0dd83ec99bb143c3788cdc8e2f08bc38b4c3386de0dc4619421582d208525b3c45120212cf659e8c2f16cd358e1998d4f863242da45fc62f117e5022696c6ed058a1c72245c473091645e221bc42d01710e4626484370721099e1338268977306ec0dc855700561bc45dc47c58daa1f1238bc31924d10aae60882aa82cf1da43678c3f048e49e40b34347862e0d1a257c4af09821c5a694c317138934966178b629a43043492c4a4f8676293a68ecc110551346681a85232065345631e80c31dbd099e92582669823130c16e8c1091eb0c5c4e94125822a2b5409288f49a27010454e4d119e763dbc0ca8e0c87cf1cfc1f3823899df0cac6774d0f88764eba685c8cd0e9920de28184cf106d0fb61f685f499cb16ac6724d099a9e2fa2646c22719192d768f88b5c85ef13e427d82f69a0b13e43ab4cefa66e4cd266bccd71f210d761ae905f06a242da1aec35506b9335e7cd83531ecd2c6e22c8b1a908b133c42247058e0a169265dcc0d10de43542d2496792ce) (q (ReplayFast.packedGroup 6 0x466c0fb9173204d0586730816f005e037c2888161040a417c103c46d08ca4f4c46e420582de3fec82f8199218e10fc0b087d123361444236866d219207dc81380cf07250586531905e81bf431c7fd85671cc214446d281612182070421f80df0fa21f6c42e804f10d6227c43690c51a4640f410283a1077607fc8648675129211a477688a1204e166c7cd812b118a18e2102d0c10a224a6423684652196190c33a840f2232432428287410b0e07fc88b85b3099a081c37b938683833fec7308da51b4e1f3c0c3819d0d0e409c84f846908da165c1e881c1072e081426141ff8c8a305206fd0bd21821444730856702be1f6c43681ff08da0e8453787d90f4e00cc8608a7d10f61edc288846d0742086c05080df00b201da0ffc6430d0e19d486290c9075e30520b0cffb1cc236946d3843502c242f402781ff0f9e061c0ce931b07960ef4813909f19fa165c0e088bb040b0a4c24641ff809e159c730843f0fb6227c228845b1a4618c430141619ff6159c7308033264624e2017ceab005e058485e82050af207fc1e490c1042214e4357424383de07ac7769423204d08467fd8161217a07fc9fe90c51d5600bc1e490c1040a01240b786af0ac23aac01c821104861eac8ba910b03120804813424388a2029a0ffce611d56090c0b090bd03fe0154102857903b21e320ffceab1cc208141218ffb1d5607fc730420582c242f40178205079201248608eab019a0bd665b8eec841b062429793bb252508168638eab1cc2090c0b090bd1d5600bc102805523020544730836d074205bc2888da51b4e083486083c7218a156c1f98eed1292432432282e5207a35c48138069020e460a172c1cb012e0bd2106c2e51d55081673082431ff639841d0816f0a220b9486083c7218a1f3c0648eed12924324322940e82c300bc10683a102c211ac755905f040a431c1fe83d5218a157c21a803b06d205bc28885e7207a053404382370a06032c776829f219219342ee858703c61fb4093917b110230642d8837d0dc60694358884c8bcf15ec02381d30f190ff64a5905e840b0e84102856515b2474c06c82370196227486080871dda0ff481e446b82c2083423590c70af614e60ec87fa88d70584106802f07423aac102846b21820f548628ad923a622742b2816f0a2208dc59a808521922524776446b95b2474c44e8565046e48c40438085219240f477681cb22d505861068eab005e0e840b785111ff615b423590c702c2417c06c90c107aa4314499819b0fb621b4065838f98323bb4864829f8cce4ec20b0ceab005e083423590c704223fec2b683a102de14446d28da7046e0fec860868107aa0f4c862838f207a108486481611b4a369c02f829f033e062484f902722a205e414882dc853f17746d28da702be1f448cd9189000e06cc813820722a2248485b829f05b90586864856d1d5600ec7768161037910864a485311dda409c0c488a10fa2057a1c7c1cf08420e3a11bc03b046d11ae7fd856d00760e849918ad887fb0f5423590c5166a4322106ceab1cc20834121c0d520bd08367308eab007605bc2888da51b4e14e410681d90af64cc42ff86811ebe18641fe85e50bce45b43ab8469024204a4130825b1b7e3c6c8b9909f211e409c12187b92429083629c8e611d5600ec01783a1218e100c56c88350f5e08322ffc8331cc108360b785110192029c77680d7010e43047cd903d129200948c381cb219242dc813820d158514e67308eab005e0e847fd8539218e07fe06b81ff2181108696988a483ff08440b7851103fe43142e587d1231203247768949236e3e6c864903d004a177485b8207036507fe340816f0a2215bc5fd903d019211a477684210e8e07fa29ccffb1cc2100c47387cf030e409c06483938e8e3bb2017ceab005e417c2ff8393217a012406592d91dd90e4e2ff802f20be3aac29c889107263aac2ff802f20be217c3e887d923121eb406c90c10cce43240658eed1152028c0f18866915300ec0658eed014e021c433c9412079217e7fd856d007647321c9ceab0bfe00bc1c9905f0a7322bc1dbc04725b10e4e44888671d5600bc2ff807302de3fec0f490c70806417c56b84cd0c8643042b2851108ca032c42f840f1dda21cc21093d3107a43242d185d90a720edca0888950726087c987489190ce43040b7851108d9219e755802f0d5f036482f46318bb640f22ffc02f20be342c7554237a2fa0dea017c07f1d56398411b802f218e1a04419402f8c8639840b7851101ae43043438675219200bc2078464805f176486285870ab639840b7802f217a0eb47fd87cf087e45dca0787d10fb64bf4435886d10de18c42d984099c6a22a2017c5d90b0e156c0178403075e457c4b291d310ce227444885ff0b6a16c436f850503521abc42643fd82723d7c13291e5026908460438085042240f2172c0d71cc108de7308eab02de14442368832846b15e4972420587fa100c86083c9217907fe86484d7204d05be102816f046e481c03f8e6103fe08d482f8409132108d6591823483ff08140b78237240e01fc73082cd03fe417c20482e50c22245455a892b160d2ad6903807f1cc2417c2048ab4922b481c03f8e6103aa2c1a204cda51b4e06640c681a3034e3fec813909f218a2c0c2cb857505220a4c2e884db18210b960b78205046e07fc82f920700fe) (ReplayFast.packedGroup 6 0x3d607a8ec083a304bc45941c195aa0aa20b8c159182505be188807e824f36846c8847f18ed001e8c4800681eb033c70940e780c6010c09340df8742119a053c3a901e9020e1d0838880ef036c0678ee8806b04ac27f402f810e1a640534023878e0eb2007c16f005e003c01a81db0046010c06f40359256008c03b90c120be010c01a80ad011e081a01ac02300ee43047fd905f00860754054903d006a431432b819b01ce178c0e083a1010642f41b68bd30af20744813815300c6166c0b889190aae1b1430b41d1833607ac00041719b4a369c03181d1040d00062b0858d0a5e2224445919b0fa605c4000910a83a3054c2cd913121e224643518c708383066c98190bd0752020a073d0c50ac2417c0cd90c121921a4c10283a11832222444591890fa603960f18003221500d60ea903d008636946d393fd217a00d48648663040a0f0c1eb80e7032e31ec84f870b01c9039e10283a127fa020c85e4035808636946d3803507420f0c1eb8083032e060c84f90272456039698484c28107114447340358086020c0c1803481074e2c3e89189037a33dc77640779ff6417c02185f70142144421a805b218a066c0738bcb015a40f4041808f00ee3bb486481ef0cce4bb4236861b1fa60e8407240e78a22016c862819b086a17dc05081d5207a01dc8648667276211b477683a1079207bc04480e5a17a4e2c53788e70fa2140453e918910e206cc42185e1081501de02d90c50ac2066c03b83a10792306485e888b0fa64e2a03bc1f100b64314326819b08ca4c0c20790bd222e216c9c5405b8cf24d72011c92b1ff6008c86285610f9e01dc8608e6100b6076c6d28da72412480c07283dd009e15e442492cb07321794933861c81cb0ec42888205046a2e1c33490bd2192161c2da888b105a11448aa40238046016a03bcffb00b6076c2888681038211a425c8ae51cc2486401190c503b601dc2bb8fd321961d5c85e84f91b7e023c056804b1e364894990938280ef076c6d28da700ee1862011c1db1b4a369c0118077a2da04ac7cd405b80b601340ee905f1cc202b404788dc80b7398482f8a631cc2417c7fd851100b6431403b83a10b9615840cc87db10da033c1c740779ff61584730905f033211b433390c9046a42f49058c1911161f4c0af405b9ff6417c42e90bd0ada144433c846d074210d40cc85f70142505453788e70fa2140453e918910e2033c4218eed08160a7c1f590c903c61ea481e400f805e05bc007804300b601dc0eb80dfa46602b203bd0c71ff601dc06f85111ff60394860856727fa42f402083f901ce0e8494e40e7a7fa42f41fc80431a4640f42ed820519ee190c3378eed0c06181c86440e581ca037e862818926ae409a03ec293098501de86385670a2201f486080df218a194403b83a118fe1a2c29890270a5e222c3e9815c80ef431486090c70086348c81e85db040a1a2c67b853100ee3bb203ec0431a4640f42b385db01ca431403e83a1079242f4210815f21921f6c43681fe80fb039486280431a4640f423686752192161c67b807d1dda018c528902681cb1a1c9ae405b805e003c863816f0a22417c072805b01ce43040e890c5031e409c01ec0630079074632a804327fa21fc85e81d10aca0fe481e85db0c0622548c4881505e9039e0218da51b4e103481e80e7218a063c0d29027213e018c093d30900fa0f041e9931881cf176c1ea821108da119467b80630c8619b42078eed204e432440a881d0b1d016e288805b2182010c206903d01ce1a5463f40e7a182417c86393fd217a31fc1fc86910486297a02dd05f0086431ca0590bd0aca103481e805b07420f540fb90c51dda194c40a8b9b0fda409c09385b50b0a370a02dc043081a40f482f90c708da119420783b71dda039c40a90c50d1a1fb431a87e100b5039e321887f042219b40e8806321924aac49640e5a0be003c0178da51b4e3fec07381970336060c84f90c5204e018c072922b0522496c679421180860c02073d0c720be3fec007802f02de01fc073905f2182341c103c0d31dd903d61fc88e681cf0e842b38da3086a0f241ea90bd218a01040af8a6f0ca61f5c3ed84c714fa1efc44f886d10de16d42dc85370b12162c300886117b2039c07a420588a22e2206fd3fd217a0fe422b88e680b711046e19026806b372c813400f805e398406f804d00b6075c78f90c5040a06540d486bb22e21e34813909f219642f429f918704a6097c1b4803522a240f48478f1b1dda053404480e927060164007420583ae264203bca9f204d016e01780df1cc205bc82f805b034e068c862909f0aea097c12982611e36423c8659305006203a485e847f01f601d43e188351171016e82f8e610a22016c531905f1cc201dc1d088dd03ef431c862855b20be194c026808f015a074481e85db02c2409c4a790c90d1a30642c381f108d22224207930e82c307ac2c685b510da1f9203bd05f040e398202dd05f1cc2431c531905f1cc223742888e6102c20e8442e90bd006a28a4864820500b607dc3f187a700ed058646e846d08ca28a4321840f219217640b082058e8e409a0b0c1f7165e163a06fce61218e00bc0b78ffb0ace037c82f8199087e1f6c43681610742033c7768205218a194c60c852f2192409c4a78a62840b298c0678eed011e144451490c9033210fc0678eed0fa2)))) (q (q (ReplayFast.packedGroup 6 0x3e3c15a815a8a5336dc437441196661f9457942ef85de0722077c26f01de09a21f5c7b300fd0d6e37584dd1fb90d6680590af033a39f21a6c0c726a10886193862904410d2e36192cc863738cc1af416f86720d7a0b5c1931e75031e063816f25d21dc439a823302d6184c1ad875c8593140c2808a1e82df0b24063816b055e0c6c0a28c4f0a524b543b984c509b20f440b7834b069a26944d38cbf1f5d0d360638fff055e0ccc5788a23146a285c03a85af1cd90d2e4cb89f906961c7c1168358863705ac18d8ae9069a32ec520434d99761eba18dc2af16a6265c4fd831b0dbe0d321b2c9fd147e289c36f8836818f0b2406389a9018e05ac16187e306ca29c46178a8086cb141499c8996818f0b240638a450586031c20882c302d62cb49bc8908818f031c0a283eb18422ba2063c0c704660b0c1f58365184217fc296877b02de0cca1b2c2af18420014574877b27c60d9450f830b0995167635a883a87d70b0c0b582af0b390d2e5af83eb069516764fd89d90dc220244e240c78592031a25cca3f197627f2063c2c3018d11ae6d48ba2863736a45aa40c7818e27a4063816b185e27ea063c0c7063614442ce431b818e279c15789eb13ca133c2d2887310ea265443e88ab0b5608b436c8ccb0e8a1a2a063c31b018e14440b58005055e331c3568a2313e226749b886d88637031c083816b055e2ba424a86e1099e0c6c28288510f8647a435689a5242232fa18dc4cf14861c144fe40c788d627a42358a4102d611ac063831b14790d2e5a78deb16ad0c6e0a289fb146e0c6c1a58ccf144a12e4517434b934e08b403f83eb0ba60d2c50c446b88d6031c2cec00513bd11ae063800508d61b841578421143e4dc42ce446b800a05ac4f840c782d6031c5d5851115521c62063c16b055e1444554846b13ce27ac943887310fa031c4f1446b8dc211ac380811d06361c148878ba88e031c043828a348e03141437085110d6a1254426446b88d64a1c439887d0b3a2d74380446b950e0d345b4435b84c230121a5c5ad1cce0d2c723434fa082424a1a6c4cf0b5649842d241d588d61eac70381a71e5d05ae0b581d506b60cb41a7834d2516423412e8bf686b70754996816a83ab048c0b58737224647741a7835b05f207549e742c79e12063c7884281858e0a049098e6a86670fac711416b82d61eb419987790fc714443e7c9a7000a26723d6c145024604d4099834b039a0954179433382d60ccc1c8c77906af14442104333866605ac0a287790a2233444688a3686670b0c0b58145024604cc07987790a220abc199877b25c6487c1b2830b09960fac5128a19162e0e44517433388f610dc3e7885713d10c9626c8cfc858f0a0471781831c710a0672492131fdd05ae140816b065a0d3490282c9156e03cc157833319a228fc3d68b3b0dbe00149ba8a1e82d70a040b582c715d105ae14082af02d60b2466889d1147e279451e8a33064a132a0b5c357134627440b589e485030b0c3f189eb0fc60abc4eb828113511fa69bc8a448fc70b243f147e59b3e2f8a0b5c16b064a087c05a901712423b6a3e1c5050fd21f0a3e7c7e527461f3c4d347e593421eb44e747e3855e1f8c4e18c6913d11f8e3f19379134d1f8e9bc87cf8f5a27523e1ccb10f5f36a451142a58dbe1c9435a82a50b390a060b582808f5b044440387548f5711ac0cd81991c350d661ac835b06ae41fa1acc3591f891e9e4f48b6714491d0633891ad282603e2399ce131c421d1470e471f8b5e208238cc51710de30349278b2a8def23644df4267848e0cb4161916f234a4aa413340c7932a27ac2d580c68443088464e46c582ae495a361c70724e91ac63b88bf08d5f09945f7469f8c8a41d234cc2cb04d51a2e70b8c0880030624000463195fa29920ffc55b03fd0fb639d83ec82cf0b140b345078eda141a30ec15517710076902801c852b0a54581461b8dd6495216bc40305ad181e0c387ea86b30d647b74221919e08822f2c3190bc917fe6178b3a888b11145b745eb8b361a4a2f3c8cd178a235210bc62f042e50222f2c81f104a031471a84e309c2223a2dcc47f1ed516ce36192ce8b1706940c58f488b134c5c8a08718806300c490a45399b6237da29bc1891c7114c6681869f038110862108a44887f10fc52142e38e5a0b8a266ca090eea282a25cc11d101511ae7068f6f03423c8a232cf691d26035470a44579c2232bc7484437886e290221fc30f14810a3e11792e6851b0a3c1464437800a288a210c005144d10367068f6b075e3dba205c0d301b237ba1fec0d71d090fce44b8abc87d701d450c43c38742174217ac2f5078503c60549131025e03c203ec29100f90f2e21e845116f108c60ea8230878742fc72e83af21710ede1b78371086d0c4620f81128463024c90641f1828e04e2072c1f104621ff43fc91752312039211ac57506222c0a03bc077046a3902188c597190e01bc1884209903a08221aac66d06a908d611a905a81eb03d47b34399874211b21aac59106a90196030806487274c249c8438f819a3b8a1c4c07516d90c460368a4a860311645c342f585ea42ec1d88e5a85eb0ea41d58e5e853f1bb4145871e85271ccc73985ea8487100c11b423581a23b62103c575236907de24791808123024401a41ef8b2215d42e841dd955a17bc54c931c80ef01dc72e80d31bf9) (ReplayFast.packedGroup 6 0xd4e11c82c302d21404376934d06c603cc2d383530f4a2b421a9c36301e608e416185a702d21e941a9436382d23c1c11c86ed05864d340b48501125e2b440b48353997626ba11cc23926b205a211cc169222621bc6cf8abe84330d4c10c81690a0208e4289886f1c6a0d8c8ae8755157d0d8e10c81690a0208e42898875115621c42dd886f1c6a115426389c1251e481407984850d5a448c2fb89ab193a18a432c8ac884330d4c0b484c70a0208e4289821910e10d4e11c81690a02144c4378c0326722b0211cc2390dea05a4263850123664de437b8871043226b211cc3a1137a26fc3bb899100fe49147114169936a26ec0b489b10ef226fa0b4c353137e26ec1b1831904721c944de8d6925ce26bc4d58a97016a0abc5ee89ad0dda091c0b4436386321dd49578461240e10d44c889b71ad2491452c435386a626ea1b0cd9f0f6108662dd826682d302d4314915d11be23843fb87cd043205a48a9435f9bca446c250435384722b9c18c913911c5059e091873702ce091c16286cf0f1635f489143518d9e0ce685591228487086c12182bc80df01bc03e433382aa4dda18dce7d030e40ba182ccd51bba06845fa4301a1e6421c881865721f10b06160907120f6191c83e42c185821944325908085831a7c83942bd984a193c32a90fc8487193432b90f4846708cc06580d31d5108ce77280d91d0d08867b281a71c21081628287250bce1d220b7cb6b16ae2c045a78b590e4a22fa0adc565048505163ae91e503b604d2063c16f028a1db40ad80c7044208141a886cf0c12310c0ec8232840b05143bc816f0eda031c1b082bd0d9e30fc6218507237a34148ff8ae10956137403f842b040a39e4061937f016a3bea15ec339044305bc9a2814582b6051411042b5a4ce4f22110c221147a0c6c110c16f04420ad4997917e856b0ee40ad4233a3d639ea110c2210466056c0a289e484430884119815b028a28f2110c23302b605bc06382b5067244940a2822114da349215ac6e10222056c0a2816f0e6e00149748b9d161e0d4c88e423382b60ee418d4221985e2bfa0adc0c702de056c37a87ff0eda14e41b182211a364a3c19c82710466274405a8f8f1da245cc13f8f510322388a119c0c706c60c2c1b3821b0e7e0cec16482c11f1e4ce41828819101e0af2110cbe10d9a0ce20adc0c702de1ac411989d5148205bc06386b104420c0411982b506be3ec496a877326e6056c23383eb06650d7e6498b64856b0ad459287e517410ad665d8b010fca2d5a119c16f018e1ac411989d3046605bc11080c70d620d7c36f8005060202d44618b54846705bc1af8233056a2742119c16f06be0cac1198ae886bf05bc1108301018e1ac41af89d30dbe02d446189f886bf133c65d85a510de367c4e24301818e4f3c196812323ea1cdc64542b5818e1ac43b99373056a14e2119d2d50ee610d46728538844305bc06382211f621dcc1b18c1d06710886180823302de2cec06386b1175a2c8405a8221156d0c061198411046605bc9278c2f0f6221bc8888b57018e1ac49e780a116221eec5d0423382de031c35882330a223ec43b99373000a056c1b185d300fe218c94586af06b108ce1198717018e05bc358823313ce116c267851b10de300c4e1423382de031c358823326f21252119d379000a29b45874205840a0c020b7c16f072208ca1a9c4e919dd05be11980c7028a24ec3bc851102de056c21b846b1462174c03f85ad00ea39f41a984b882df08cc0b780c7028a24ec3bc851123ea0d7c18584370832144421b8005139602d41138629163628c46678d148973399c1958b4488d71de40a2851109b2333c29384350e4a11ac0028d0f139511ae4ea8b17145e28941958d76883327544fd841914490d961ae90b115a908ce1b28233147d0c061808b93089a2e721aec0ab21390b061ae8cd684670b041b2816f018e11ac24789f713a2288420c8a3b04661ddc9b0858915ea41bc8d389a2883310643af416982d2042c154446b88d60b061b282c114790d961608365148a11ac6ff8503144d0d961b2846b0a0a4ce44e287e513e111ae0b780c7065a4adc0b78d93018e0cb40918e051c5646944aa811524362faa1b2c2c1063727543f28a2485830b0437a8ae885830ee40b780c705820c6c235823306be47d4185836486371bd418d8ae8892b36a45ce431b8dea4d9c18d434da67227e2160c6f502de190c160877d069a12e2160c6430dea0c6c18586f515d21254267852927a10ad62d5882882df0b044f582b505821de40b789e8864f17ec2298327044e18a43738d0885830ad41c882b5018e24ec3bc81450a2210dc392816f144a1d5428585fb11b6237c42185bb149a213c3a486ad198e28dc2ff8a2f199e28c41608c39198117fe05b862682df0ad42888779018e24ec21b816f01e6215c08388d082df0ad40a281390266047c90280c719b2075c0b742b5856a279415a89c30fca277a15ac2b5147e0ad43aa88e10f9a320c4e84419844e30f215ac2b5091e1064282811125ea125c3929011223a11444e54539818e056c1b3452d8c5614e406780d51d15106651c8a270832275a15ac2b5147a0ad452285050f4d0ad615a89e5056a1b7c51f811123910ad615a852c8637031c18d452d818e27ac1dc922706160c6a15ac7e926ce0ee406382b528760d7a15ac0c706ce)) (q (ReplayFast.packedGroup 6 0x6430d42dd8dda1c3c054801901560b740e042c3869a0b1412385550e6e02841358269025e37a416187831412274c26d85271b3e10d495d455582460d344888d930b66091c16282fb0aaa1b4400c80ab0941155658c82688a0f1b3c891434d886e288c3f289d284cf099c21b848f1469099e1338507148614142888107091e1df4520834d141223d4913434d8e960d32133ca3504ce4b2451d4267911a041c8c289f904ce285a2a8cd2f091e1e120a2c92b026d04f60a2813c8033006409e4333866604f21b2c365027915369d0813c81e303c409e43ed87da04f2262c4c502791286250813c824b049409e45458f8a04f229cd21b027906de0db813c890b121409e4531980a04f2294d1ed0279146e86e813c8a33456c09e436d86da04f228bc60d027907660ec813c82c7058c09e41d783ae04f20edc1db027902ae055813c83a7074c09e41cb839604f20e7c1cf027907360e6813c837706ec09e40a9815204f228ac60b027907a60f4813c8a27185409e43a78c2204f20b2c1650279077e0ef813c837306e409e43a3908e4b4215ac2b50279038e1d383a301c5141e58e87e5143d0d761238268865b165c55542c3865a0b0c8d292a922dd001e8cd8006803300641ae42b580320ad2199c01906650d9600c836489bf006429840f1803203c2149c0190525070600c81c0898b006446544b9803236e2250c0190c39049600c8124892b0064559449380321ba2242c01921e1120600c85c488d700646c644678032363a22ac01915a9104e00c92668823006491d4409803246c21f5c0191061042600c810887c700648c143b7803244c21b8c01907c50dbe00c913686db006488a43638032155a015c01900550d661ac8363033e068472c4363a49a3fda1a9c3a10b9d0d1616e82a8859334fc9398c6e84f7111c229845b173108e6309813c83c34e7409e41c78d02079a0e2c6b3027903860f0813c818f1cdc62e40b99a3604f2014c01902aa4562010c0190eba245c26d871a8033008448d821911ee086400c84130052051c18740ad84321e02014c4090042263c00c836d18be104c26289870a0a1b4c356821912c24a1c4388a4d232640ec4a94021892600664aa80b90042006420480b906e2086401480ad12c625844ad89590d6a24d44ab80c701c24d0a063c019043202b44b1840912c2256c35a89590aaa151436d85510c2e1e1c8f1895e815b23b400c80b906da0dc41b780ad018e260c4bd822312a210cc1db8e6f257e19d413d896e818f031c01484cf250e21bc71a8317254103863108029177e114401440ad8aa2153431c8029018e133c05680190e4210d428a886f1c6a03843b3898c81c3102400c8219005202b406384cf0e4210d428a886f1c6a1e1c2a285510c2e155436d893701c204ec4bf40e1899e1c8421a851510de38d41b686b521da4424070813b12ed038661980af0e4210d4201918e818f00a420480191302263c4bc84c7018e262c9eb836310dd031e01484091302131c4bc8019131e02e41b88451250e21bc43d8e350f6e031c6199343015e25b426f8922818f188439283170ec502b600c85010a0a260a014c409003208644be898701c225742aa85450db625d401488ed0446031c056878101720db487683f906ea43ec22f896a818f102400c82190aaa151436d80c706a64222063c4090f0102b62048019043215542a286db0f024422014c9750812261c00c80e1131208642aa85450db615444c286170f0e478a013c67303c9006605c801912aa008623089128033008400c8410804310d448940198592006449e9339128e253411c8bdf10de18841f58db4803324f400c8029004e008406381c7018e00642a880270a8a02b40e283450c31071606381c488330c5c960441188121b5c4c3434581720dc41b78344881302e44aa8971121e240c3f288ec87d702bc6194391987e04f21b3c3a91ccd0d8e71a813a868b244c4a8834508650d4e34086690e410d16333867503c90ce672a89e6838b0ce42a88027038a079a19cc54500321e320f2c1e5027908e616485188433031c09e41e783ce04f20b4c5e506320d1209ec13d1372041c0b4821909aa08e41dc9205135e26cc133cc0d128908e609e89b9091e26fa10cc169027a26e42478219077226fa10cc169027a26e490e89c10a0a041c24792050ded04f60b48501267226bc09e8169098e140428b887110864bd413382190e4a270490293cf01e6028446486ad224647742fb8769215605a44f38ce9158d086611c83390d5a08644d8831902d2131c280851710de38d43b086dd027a2f7c3108db5015e0d8c9a08353058a23a21b1c219027a0ce435682c5048e09a409182670f1613e409a836316f634b21b1c219136205a426385010a2e21bc6da80af17be18841a9c4ab08662b1219cc169098e140428b812310e216ec1338df521c904f60b484c70a02145c43885bb04ce0ce435690e501e648140b484c70a0208644d8851710e216ec19c86ad09020da4872803f10e621f44378db51c6a031499c8bdf0632249c56986df25821bec274872b0e52157c2c380b10166348409e433982d2140499c89af02d2140426392f5135a08644d88267137e0c3c4e08339279d099e0b491f3043311ec19d85c3043226cc0b4850106a64cec4df823902d2131c280932f04ce26ac4e0840910a9) (q (ReplayFast.packedGroup 6 0xdc41f8836288430c6428884211a96132a23ac775144a1dbc3ba851108420c6457388e3104e20fc4ce42158a2208548548421195a27c2225c971042910de364836287fb0ff4212897109b64abc18c84350e4a283c47d8a11093602dc6bd89ef17ba207c09189dd0dda266c1148349055e091c9aa849506b606ec1b744258a2228c2211cd9f16150ff6288877514610fce1f98b8514150e2616882d320910d9633f81e680e301c4015434d8b2e17aa178c189188d0b965c283f309990b0e67c8cff0e8a339a160c4f509e6170c23a8d968467398474087451cfd03361198e9f1dae03348274263889a0dd496b844a8053017c014423f869a08fc74180d91d7908fe069923683e72b3c7b68ec7019e38620eecb6d16ee2e0454a8389148d029e16081bf03e6029a00ac015012e11840aa897103ba13cc2f98427084a02f413f8d6d21b6019c131823f0f522c64348868f05860b9429082f086670fe468942f18fc6173c9bf821d1e76061c79142e588c2143400a8097047e07742798425153202f4033842704c61ea43478b1912e2149c40d9391025e48bc19993e10ae2091c13642c388c213646678cfd24ee120409786a1226508fe0ee8a9908c2005404b826321b609fc213897102aa08fc34881d30a220a043e7423f871a02f4033827f084a109c2798971067611842868521103608fc19b8cdd09721bbc24282c303d1098e00a8461012e077454c827f12e207341c68025047f0bdc19d84a9048e2e14527858283bb14342308015012e25c41b2932b155a077409182eb05ca45cc0e6867309fe04dc13f8d6d258e1ecc29282f1070e08542d9823f04c62e1418a858283bb0ff4230801502aa17bc556812308ce0e9c0ee43fd86ca14342308015012e25c419d87a91a0e2c6486d91b9155a0f9c09182eb09fe0bc41fe92c70f664dec29293d3025e16cc99f869887fb25c433588930fc50d962309403002a025c4b8851102aa129c25884770a4a4b0c215848506c609fc86d86730cd6077458c88930f9d07760b281e8814f10dc6fd4015802a0e7c255846102aa14940538673039a0772053c461002a12ac292839f02aa029c3d4866503bb10bc27d83ef020604da053c1dd002a029c1cb8461095614943358971073a12c425f833b0a1a05542d285ff03d202ac63c860901dd029e23084ab0a4a25c41cb84b1097a12fc19d850d0d1e108c3a0807f014e048c175821509fe0bc41568b850596127452b904c814f0e5c03f85ef096212f425f833b0a1a18fc19a89290aae024c156817f170a0b2c2c1401583ba118421684310c6a005429286730cca118427d8a99255e085429384f302aa14e40538a9708c214341578b85048e0d9468e84b90dde059437f812f03d1029e66390470d920cca00ac461255e14445a284610862005433586650ce6148426984d9085a4abc54c93cf1632029a0facf6d1ee20fe47b540a7862e347c19d80a70c160ff47b68f951d8e0d0c0fa8f89162a3d1a305c33b1ed63e4c762834303ea3e1c58a8f4487fb14441118f6f075228c2053cf691f463e847948f9f1f3a0874053401588c24abc10a8015062e43647798223019a41a40e68eac842b14445a2401588c210c421683ef22960cec19b830b03ba4abc3108511035a108411187250ec61f5446f82af0fee085400a41dd88c21dbc292853b095618d41f381dc85830b041fe4103820603fc01546099b260b2a2ffc2c303a637e22f3ca89089a2a2a2f2c0ff020600a22e7ce091c1a060c70345839d4e394c06b90a0858715ec161453ba6c610c211fc46102aa06ec17b8467074e160c0f486850cde4d1c292400ba3121d0c11f8241001614ec0da440b811e01a401541f3881607cc0df45c597622ecc27f45c39ba6374427f45b3895a2d6a205c1f3081516962b882788b1309fc06183ef268649022abc6a90e7915560c78fd889df065c723443f943e114421e8ba4886f034c0668df28583034416043fd9d12036c1fe437997f20de40d08fe48813001c3e84379834e2fe21a6cf6d1d2a032c763434588a2114c51d4339861a478216ec73703850b060f98e8901923a8215ec5652385090e16082430ca60af2161c5750d1d0a9e45b837884cf048c23341678586099c15382dd0432223451a816713ce4d640a3876b086d059e13382a70432059c1a642c384ce0a9c16e8a2325624924520426793f20a9c6178c0d13ce21bc133834d22264a0c51d42a794860a9c19c89f8854f290c15389e702221b9c392901a854f086416e8147069a0b141238d930586086404686ed02460b7448884db026e040c153835b05da0bec1b784f509f20d1422a809f004a0e541b242ed8dda0b14153824705da16cc09284a086b731343688268854f091c15391a50372115216ec2191412288c16e851106b610dc51680b70ffe290c392849b17ba27e44f382c3279d0b7651182191476140c99c89f905ba1cdc9e7855513ce4bd4263855114690b7610c8a091476288c281933913f2290c3c1843f19a20b7451a81391caa03cc4f388c9048e1ab46f4435b944614446678a17086e1ffc521833913f2048c9e7813301e60b0c4f3924f10aa33044ed4339843228248a292e685bb3344161833914690b0e48885550e760d341618409058a091c27784f50d5a0d34488826705ba0d6c50b8557147624d4511455789b6) (ReplayFast.packedGroup 6 0x54427b84f500e2058c00482fb067a1e7c495814f07aa058463b8d911896366c6ca803f0aca20541fc93250fd90586004825b02c20b4c62280d31ac9058610d821909ea13dc12d82fb04c205841a1879282c329e410f8af6829f24ac10c816d029e320463a8c7305a605c20a7c1510f3e0af40a78d611ace35ac66f855f0bb6194c0b0414f843212c425984b5094e0b4c0a78c5702e231220a7c2d304324df43f688010fc2053c16481710882338a164cd7f04ea33d215ec151008e11e425b41718686069453c416d9b2e366c329855b0bb6058401e8ce682c713dc0accb19026d01c60ac805904c213dc27a84f300e22c6460781710b8a068c1a1812784322662038c059094e12c41ed83df00e20564609821b0afe0544495842f081632ac6d2407189ea13dc02c825b05f60024130815909e601c46058c0f0b8a0b4c0d1899680e300240b1821909ea13dc02c825b05f6098425384b107b60f7c2bf815108f224ac2178071011e09ac0158057024e104410c8ce31ab60634169833e824f2f345f38bd117820b4c0f5818b04ea05b2038c059094e12c41ef83db02a215fc495842f02c602a4038859715561c345f980cf18c5016615e8127067a2c646a98da11256378c0b282191b820da4644803f009a054425884a705920f7c1ed8bed085e01641298d8b0823068c1a1899880b300246d0821909ee13d423c82fb1ade0b4c074805918c209ac67f818d067f29e41178a8280b30534044881500b2314a164c2bd024e370419e8b190012354c4958de30aca322401f83a102a21e7c63088150fda45ec1bd83f91b9a0f546eb803d08410af60eb833c824f0cf458c8009074211cc09382c91a7e287c10c8c6f1172474c44e85691a7213dc27a892b0eb635343a285db07f2250c3008d450dea190c6ab833f0265049e19e8b19001201340a884f50962129c0938d91043224ac0b2875b1b7a158c3a28411223222548c4881518a21e7c15e83da882308bc1168a94857b11e425884a70f3e09ac1ef8bdb19da10bc24a4127867a0e8415e8c77024e22e4415918902a212c4253841107b636543cf80d31895104658c800902a211cc25884a7043224ac0b28d9b08ea20542178c4b0f3e0f7a15ec569067a2c64004804d02a213d410c892b02ca10443ad87df08fe1d142ed849b0f3e30d440a87f3113e0af430083f90ca631f41ea8c80893711e425884a707be0f6c5db842f019e30d41358c67092b063455d8a9488230cf402683a102a213cc2398479043224ac58c8165092a1e7c23a92bf09360f5420884b780c61276054802a8823002425884b3082216845da44118c8619c46f3841118c5126e27a84f308ee11cc25884a707b212042fa866b0a4a10fc6e74495843211cc25884a707be0f6c217847588ea08a41168b7c88eb2a3c1178aae88cf112c2018dc10e8a3642225cc130e8a30b2217c66d0b7e2ed20adc08702b510866e08de30aca378c3298c610823176c27b88150fe6227c30082c30582063c5cd440b9b3634e46ce864902cd0ff60d484b6873b10b4217839d0ce618e21f6c06500f10e8e6c1819319f10d7e028804d02710d5e1ab8ff303124082038c4b5096211e403843578326067c7ef86451fc1071e0e381de81a338ec0688ed486730cac19c433b8342334a19ccd9f10de4f7427184e107450c8618c924f103e3c72089c113278a038218bd2c90aa100863b58020854b142415242e384320cda170c041118109ae0a9840a847b14541f6421782ae1a941b14161831e0582078c0ab01e1085648384c482df02ec317835e816f05bc28880b7135226744728005042a269a05bc01b240e05bc05b8a271436113403a8bd713ad02de00d92070a2202dc03a88fb042a28c205bc2290632006c903807f1cd2388c72480251c0602d405b844b1399085626d841082df05bc00d92af09b625c406182151396088c18b833b016a2a5c7798ee1055e300471b4215863205bc00d920707fa25c439280c3028601fc701807526fe22fc4cf416f8036481c10a83fd0e7e0cec18c8a25042e4b1c854846102de0cd417e90b6842f113400d9207047a085c1ba8a36847b0ecc8c08853070e4c341c281e70026020434e4217a1ce11840618b171ded085639f801b240e144400282150842287a00dc01b002a1dd423a8511000a28bc3ba8511168a1dd400d80150a2211d40028b1706320d5c39281ad0446085a00dc33b047a048c3c5851108ea001400d87750a2209ac230852301862c5c1718ebc84d71dd42888475003609ac17082e384462d12170c0c3162e0b8476e426b847a006c39c873b09f2048ca0182e3085e1994070815104d50b8ea0190e904d7119c242816501c104c60b28466803713e43ba823d024611d4288867f0ce61a24135801b095613642698521085604c40618005162e3b1c76283f91d9509ae18591a5149d006e23a8511000a1a24339867f0eea08f423a826b05c60bcc27c91b9085e006c60b831f04b2079a171c0c3162e3bbc170c43d145d09ae34485270ce613e43ba8025085e2c5c51786890ce61dd423a8511087a3be43178b44847b11d43ba933d13f611d418c872d181a371c08e88cd10260d5c28582fd25ce0c843a6833905c20b8c10d86ad0bee0abc11e81ad198e09ac07081e5230204bc7c98c9f175d0d5e3b7877506ad0d961b281de87e3))))) (q (q (q (ReplayFast.packedGroup 6 0x77c04d81e882b319141ab414f82a205540704105802204140764145865605ba076c13902664f041db40eb8ede1d7204fc0b7163d02468b680908113426c1c78ea4810b013c6914071825e3cda02cd00b1fc606547174051832606a47124031909e106a005c05f00550026239918109ee13d4018825f04ca096410c805900e2014407580851a7e34e469892e1144e100c6038b1900120bec1698b49150e0c1c158800b102d0216018825f04ca096402c807100a203ac2fb84f7011202140d281a303160b0416185971b8609cc5f64085811201c4028821900620964132825f09ee13d423984b3010a2a2c2fd846715222c64944800905f62a4c53c8da105a635ba042c089074200c412f826504b20164038805101d60d0c6c8856501da119c225823701b202141178d951896030c22f8aa2811300c412f826504b20164038805101d6086404f8b19001202240768a948113086404f81a5034603b45bb8145011235846b38bcd07f20f546b241459b22056c5ea83f907aa3652076c343025e328204fc0ed068636446098403013d03b62fb8b77152a06940d180ed183636ec5ed83d506fd03b61fc8403183e308c1ea8bb081d708646b98d351af2362c6ad87450112002458c8c0f08062ddc04fc229154d022610c84f709ea06b416982fb16922a1c183821d24d6205a038c05900620964132825f0742054427a847708de1cfc3ad836d03a624ac2c28009029a01c46b98d351af2362c6ad8c0f06d215a434d82d3010e00ec1838819102e20048bd88b511024624005824506fa1ae42f085df035e03ac076847d0dc213ac0f681eb24a501c627a803104b209943ad815108ee0db412f8071096612d41548219011217041f94089843212cc253871d07e501c627a803104ca1d6c0a8847706da12c425385970111014602c821900620964132825f08e612cc25a80710552014400481d31b36378c6a68d830686027c9448a93034a068c6e88ce117cd027e02c80510012074c6a6803104be360c6cd834304ca378c25984b504b201c4154821908e6420c6ef809f152606941968dd0813f0164028800903a63534018825f1b06366c1a1825900e212cc25a82a904320994253871d0b821d1c6e18c5b17ce07f40d18a5a80a312cc25a803104be096403882a904e201640b282650742054404f80511ae6362c6c18d5b0d360b4c0ac8241118e200c6c387ef0361027e6a98d3f1a7234c46a6869b0ad20b4c495800b0482301c4158803010e00ec1bd87ef07f606d46ab8d450bae17e2028c03104b212cc25a825f00e20aa413280510962129c0a78d9b125602240d684b3096a0aa427b84f308f2165c8a8809f09be05120adcda108e612cc253871d02c2365a0a7c4b304e208640288473094e0d0c0ad8d6f1ad624ac0a7871d1ace05860d28a92829f06b425984b5055213dc27984790b2e454404f84df029d056e1a182d300162b8a038c05902ca0864018825904ca097c0a884f709ea11cc0ad800905f601c44958d9b1bc635346c18d6b06860b4c0b88b4316922c9c6e885c104ea2ed412482c282b7016410c803104b2097c0e98d9b1a9a360c6b5834302b6094467c415b8962129c5818d1707bd056625884a71b920f7a038c1510062097c132825900b201c425884a7160602220a7cbcd019e31120a2cbd5019e312a044c03d07bd01c610c84b3094e01c438e83f30966129c38e84f509ee06b417d84731ae634d46c58d7f1ab6338c169818f14fe2a1c35a8a8480e306b40f28219118e01c41ea8089181e34d46bc8d8b1ab6338c6c3808706d215a434d85dd110e1fcc0f14089811205640a2814f17fd056627a84f7035a0bec6988cdb1a4d053e27a84f7035a0bec1a1814519be33b467882d307f62d020a2c34303d6062c52d40899a720c746094071828a01c469c8c1319ce2f540448d9c828b303c69a8ce317a2361c044c087031a24c2038c219011201c4605408989ea13dc0d682fb05a602241a18cdb13b1022653c8b2719b609d40d18bc080e334c406a8bcc80b3059410c803104b2099412f83a102a213dc27a84b3096a075c0e581d900120bec3ad805901120aa40388d9b1b0635ac6138cf905a609d45948a6906fe06441ea8be68113165c5fe8bb480e301c46c8815b182501c625984b5055201c40448745029e056c605814517fd053e6b08ced028b0b4c13a8b2c811337040ad8c2c80e3303c0ad8d7880b300c413284f503b21d6c27b825903960bec00481d704be0e84044807100b1022625884a707be372401840718966129c38e80710112056c6168c0b181e308c22582d30df22daa044c4b3096a0aa4253871d1b8235e46b08ced1b761d1413a86f9167d01c625984a70e3a36446d08d731b2e304c67384030df2064c55240598062097c6c182591ad633e413a84b3096a0aa413284a70e3a17546e883a314e900c603884f7006234e40eb81368063086402c8261011201c412d84f709ea0cf458c86bb00120bec69a8c6f1a622f2416989ed132e0ac40b08030811313dc0a284f7011205640044089874201642bf8071029e011c12d815108f2053419e86bb0f3e31bc69f8d311a9a3104074803f06d20b4c044925d0fda1e3c02b849c82c3002c3dc414f8432364469c8d9b03ae4e042b28c130012100c56c85db23a6227415d860280e30164130825b0742) (ReplayFast.packedGroup 6 0xb94729401fa40e19ac230839708564abc00484ed02a2120426c8ccf08620fbc00f84fb240e19ac26c81370b1235b41328cc719f9007e10c850d025e206c37786a70d421a62006c239043225c400f8461001a19dc331853b066e0cd43d98021258e0ecc2b7867b0b4617dc123807b258610ac27c84fb05f600544a081d3267e0a541ae82af013e07740e1810905022a3a0e1c219141504262ce82a480f71184006867726c5007e00686770f6601fc10c800d0cc6118433b8525095610ac27d84f925864abc3d9853b003e1ea48ec81370f82091c12a809f0575007e10c800d0cc6118433b8525095610ac27c81c3003e01ec05b8a8c80f7118400686770f66008496383b321a20eac86c401f8432435c734400d821213ec27c846100f6007c52a92c7076600841188bbb001a070c17b81cf0d2618d41268484801b0864230801f14aa008403d92c7076608c4166810909f613e417a833704e20b7434b81fd049e00541258b1f1c9a39441d4800c85bb042427c84fb08c2007c52a802100f64b1c1d98231177614941338485039e18d41a6876484cf08643c5423184320cd486b81b083fb086417d82f9049e0cda084c46100f6149425592c3094e14ac00f8a55258e0ecc0109403085610b433490e9021208c42bd826704320cd486b81fc846314340ef812f006a0b742424109955a0e9c133407b8eea086428880b716c5007e23081090086007c332807b0212007c3328d07224d007e08483a7003d042623083a702124b1c852807e82130e9c230867f0cca0714118804700f6449c852934300be0fbc08483e280f701ec96c839f086108c633f81df0cca14541188013008a02040e442a584320a945bb4231928211848938431073e01ea00fc2310a2a076c23086930c6a010c96390a525b201ec00f8363067e0934164433f84320cd486b846120d23bcc06990d8813f086404f432f8e6619f470c432d84320cdc52b81b0828f08640a38134828b0f74010413f89f21d6205dc3eb0ead00c60a284e90176051409f8e3f09ca1f2c24f80308037086400d428fa62200820bbcd0d0a96165c2ba836281ff15ec30b4021851e285407f802102ed0a3e1b38511068603fc1478a19064f0e440b3428f8432190c14780ff13de2e3418b8a12851f03fc0108367279e3344509828f142a0d0c9c6850125ea28641a889dc851f03fc010851102ef1ffc51840ff865e0d9c19f838f051e0084091813506ae136c50788fb0142012c4ee83271391012e3768247058a0d6c091813301fe012c05c82c5048e1bb4091832d05da07040bb836e86af00841978367061e286219fca1500420a3c668836d10de38d419f835702cd0db68898a1286af0cbc1b3813b13910cfe147833f06cd0cbe1478367065e0cfe05b834306ae0cfa197c219065e2854010878306da2e52197c21900420a3c0918be5086a04d40508b95065e2c32147c37f14360d9c1c7828f13dd0dfe1b38a1506860f7c205837f091e0e8a1bfc36706860f7c205837f142a0bf45a6848f1696444c4378e350795102e1b38b9705fa2d3a1efc21906fe1e0c0108f9a86ff0dfc10c802106ce02dc1a18781172e28145a7437f891e284c4f78367016e2e3450a402180420d9c111822914b900864e4802106fe0d9c1ef838f06ae059a1efc02106fe18a41ef8c03114e47ec50d8be9141d0f7e1b38a150c520dfc2478bdf14250f2e09d8af887472d445c68b9080430e8c01089ee87734e9c09d4021823a0d9c973872d06320dfc606881f06920abc1dc8a1500422e548fb8b0c80431b3c3628020877308648f943a384320d9c05b8146871f02dc0b3437f884a09ca1bcc13503b63dda15ec4b109e6329c6d582bd1a8908162fe86b704090d9e10c89fe86870d9c1a189ee86db116c2368fbc86cf285443b8503141d0d5e1ab8a15091e286c5098319098e444c8fe886f094603148a989c886af0d0c942833e868728541b5834306722c321a1c2190772048c39b93cf06861ab4822912286870ee490280f311922234509433f942a0cfc211886e867f44445c5432f980642b2196c0ab0939006e00d877e86573dd42dc8f0a863b010c02381e886170aa480a819b1fad0b2e10c82ca85bb1aa4351826c83c7048c78940038ac21244444888b23121f4c0f1800325210b26091836e832708640c9845108890b0e20987568583086419742bd804a10b20b6ceb51e02032473f415982b2067c0b6417f86160bcc0bf41bd9f3e3b0c7d08f59037a3e9215dc3f31cb1092e12582fe855b104c3c042a99fce41740c18ff884eb00e494842738432051a11dc219047509761d0848883db0eb48c081ed117508263ba8769167a1da412e848f04110976263850126724bd45964209967230bc5b0405180a208220b7c37902dd08269fa8209102238a2104c1a10e4d002e021808f001506f610481bc84a319547bb42418482440c880864920fd09068fc90850c8a194c84342378a8e154c30b814e843b42340e782dc83db12b498940ed817204240764195832a3ff20d8c1b103da39920fec1b1037e07b686683af21a506c60d88e630762433a0d8c3ab06cd0656814818320c5064e1e58b7280a34fd40cf805082b3056481181891fe905be72b8ca51c5105b60b686510c9640320b6d0050c8a401a0b1d3850551058622a82ac82b70cdc12e87c08137)) (q (ReplayFast.packedGroup 6 0x4bc29381bf005219cc0e68317037900a65548029038a10fc3204029956e2d4c79281dd059e065200ac289050d002e36a826904de02343ad84f50a86448c73d82971a5a03bc27c85470a7e0d3414e80150ede2aa407984f904e605cc680800b085a355455b8f9f038a10fa00ac1bf0a4e04bc0f38029050610b41a08167212a35540ac801520050d3604683ec8687221495e9302819b033437882f881af383456580d71d1d06ee1ee802106860d340dd8e44869b0ea41d88e4286870f7401090711c8e0eac836434182ce0cfe2298447143902de1ee80b680771174010402f80760fec01743359e46381c0678eba865b38849d28f7485030a0448e82fd124906560ca85551fd10c969b78e2280073db47dc8fb51eb6000c796431f8dda070a0b7c16f07fa2fe42778e2c861716542c8843085773edc7dc86491ed909467de82511f950ab689380208553048c17d41b18362051211ec37104cd074636784ae838b140456d410382060f8a0ddd06b075e41c20bfcf671c26069c7cb4171891e093a0b2c3ad257a46020b1c7b3004104d6117833480cf384c70584151c36388470e85db0ca6007a02dc1e90aee023a004c13900ce011465b805b03a248d411f813502720e340e8805b02e2019c03f9235047e0f4c0bf804500f2018c0e281e903ca0964004816502c606ec24980ac837706ec11e417fa57e07020b8c13904be0aa20b1c3ed09e2051a033c06708ae208c09c825f03d2077c9e78e4e826b19f40e04067a79e0abc0bb81c5027204d40ef825900ce02e4081413582720d0441185e500d2019c12c8637024d019e4118069279e0ab202dc1d1038a04e49e7813509fa0aa41af826504b20edc3ab875b03a608e412f805b104601a40338163058205fc232405b82720aa41af813509fa09943ad825f0472074c3ab81c5076e4f3c12c81d100c6017c0308163047e0b040bf805b0f223e147c88f6902e23e82154c13509fa13c427b93cf0135074609a84f70246143427e809b026a048c09c825904be0aa40e8882321b605dc156c46505462baa154c2a909b201fa154c527026a07141af83b700be018c09c825f0246096403f845d047b05dc1a082a305762bac76141d182720d7c09a81c5076e048c411806902ee074423242338b1a06249db42318cd6081a0f6c24d0bf6092a0eec2a9061640920e8c25904be0a8c0bf415b8b3e460209fc643047504c68e582e082270384089874f09fd03ae09181330e6e056a05bc3af0041027e95e8020811f07a42a781de80f7364c12382ed059101460e481e6801f0704007404d872e0082013c4d90041007e2b187451136180200ad0a7030a40b2006c027003e00340268021002a03840f38d07011d01361d0807f004f009c00ac971002a144416e4027803e003423080e103ce009c2cf92c70d0a29540e84027803e00340f38461004e4c3402783970649009e00f800d01c2009c3428673223e008400f800d03ce118405491b9046213e427d8266804f447c0068461013e013411980eb004d013600f800d01c2447c23081e70a5604ac8dd8021009a1cfc99f823104ce01ec6e2802505e6469412b8051065901362308525095646ec88f8021003e0034070804d046219bc99f813f08550136230911f07ce009e05b81dc803f054400684610a1a007c026802703ae1a3c319842708520c7c683806714aa07b40108231024604c2013c00d003e013419f823d14aa017c2c48b71004d08f60268d6d25b20eb4010804d003e11840a8800d0a1a08c409193cf010208f4156868f0c6a109c0b2846a855b072c01282ac867f013400f8461001a4b1c29587b30d2a46046b6802500424b640e5823101020ab612c82f2843308641564337843241120bfc21902fd058e10c8162866b08644174171843205c218bc21921ad056e10c815a85f308641f941dd8432077217bc21909510bd610c8dd885cb086418b41f1843207c216ec21916c50aee10c8b04811b086404642a58432183a14ac21917850a0610c891e84f308645b942558432280a127c2190f0d093610c8a008497086450641fd8432281a0f7c21913d9070e10c877e838308643c141bf84321e120bbc2190669042610c8b0881a708644e3404d8432007c006846102121a3c31a8633009a0544069839709b24afc1ec91810b020d8c420824d066e0bda069c2190042042400f8461255e01fc06981770b5e471405b8b7482ef0864230809f037e02dc2f340d388c2027c7238e0101a639c2084c04d08c201ec0e5821926c901ee27c873b085a0e749b1404d809a023c1d6801f08c2023c03d8020811f481c3399128809b007c00684610d1e18d4319804d075a0084230807b80fe08c2026c151072e13641ec91810b0210dc662401f88c24abc00f804d0aea17440f78595086101360268461255e007c0f7404d88c2013403d852709560e34215407b843201ec04b857502a20034230850d017a4cac0e5839f00ce13cc27c84fb0be62a64348852109864e4425c83630d4e2bb203dc04d003e00340f2868500fe118495792c7003e00342ba85d1280604fc99f8021013e06fc119844d144d013623092af003e15d4006850d009a2c6478f808f0d22162405e932b00ce13cc27c84fb00f6148413c407b8432054423092af003e05dc3218527026612b43c5825f04b20cd486b809f0382) (q (ReplayFast.packedGroup 6 0x3d1207cc03701f23cec0cb8f2081f3062c0c28f2281df00dc48540e9806e00ac388890a81cf0d04389825102cd01be023806f00c24bea037c08d008e15d49c883c30e1600f603292fa806f00ac670802b0b2e454401581f3006e021c341851c806f00ac01e803701ce07cc64b8c9914ee08d201ec02b0b2e00f4791806f1eca06746e18e0c80df00f464b8c990056165c3a38b031b8605f40f9806f01de0f4201ec02b0b2e00f40738dc303e5039e3a3802a807b00ac01e80e10cf2021e116816680cf0a9465a403d807a00ac3a385971b860cd40cc81971c2100f6015859724c600dc01588990e8e165c0a9803d02461f048d483710ae215bc19a8229043e04240cc8732807b00dc01588990e8e0cd407a8199010e385201bcce1005700f401b806703aa03a49a780fb0f42066c0d2831d00c6054c07081e9012600ac23c822501f2039a07dc24300ce075401b80e9269e00f43d08067006e03a49a781a5052903a60c781831e5d021e08b82cf0471019e01e8285010e019c0e9829505160ab2033c087050a00f403382b70b364d24a1182951632370c4114067810e0a1401e806700122c643d0829480cf021c1428037007a05fc03381e521b6208a033cb1904c2019c0d38fbf1f863dfc00f8f5c810f00f401b8285010e09840d480fb04be0b1c074818f1e7a3d2c329801f04923ce200fc2d30bb6007a074cfbf1e923dfc0048b191eba07ac16982771105021e13081a901f624ac12f82c703a603a40c78e971eba3dfc04381eb05a609f2074cf3d1e721a6c07482d3048a1d0c40b822905fd0a16129803c83533d3c0c78fc281f73d040c78f96806f00f47b781a91a223cec0c48f2304c23dd4124828512563a3c12f82531e163d8c99980e9006e2bbc402879901f611ec442832a850b062479182491ea609847ba855d1ece3dc42ed874504a63d8c999869b003e0c1c2d591d48353325c64c803d034a06a414582950492075403180f901ce090e3d4800881cf07a4073824284932c6400441a9834a3d9c01e8d17049224840ea88231ee624ac58c82611ee20adc9998f750bb2007a0d2c03d050a094c68b81d482d7475c589403d82d606947b78f65035200f4706416b82d6162c7c5818f1e7d05ae7b7816b1ec908864958008807b00f485941a5a1660a9c0d28221008e063c1008f3e854f42cc7c581a30316386c01e8f488487090c15342ad85c60a52153c68f02cd0a563c8826385e6045a11cc2390a92476211cc23900c649fc00442399d7e3d8c0678e0e83373e84794819b1ed1089614a8ca319360b3c08b40bb882602ea109c34102cd0826299804d196e01e421684f300c9002e1b7800b00410816083813683df1a1411d41ab8d1208ea0b4c16706820e5a08bc9f1041227dc08b816702d227f41c889fb099e36bc08b8167072227ec11c81ef10de21cc71a887d03561ab43ad8723083227120d5c1ef0412045c0b3839113f627dc26788f9242d05a60f78d290e4a08244fb81ef222221ec41388710b76210c4378e3502d2045c0b388f311e2489c94f82df13f6125c24f86e30dca188424789f5040a271421c8347044618b44f9834910ca2204434880d11161fb43e882bf0356241413180af055906ae10489f703de444443d882704460d243db8873107a1f9c43787f508a2029405191cd036a06ac4f08191042506ae0f78223022e083c06481ab0b621f741da4209822e0e3c0f7411783de045c10489fd13e227141128c3d22b9045e0f789f113ee140c08b89fd05624da208bc9f713e2113c15389f514fa21d4455886f1c6a045c0f7816913b227143b3865f13f6168c36781731a590a9e04f8117822e041c4f8923913f64ac4458411783de27dc4f8844910e2210c437844f0a0627d43ee92a5054e03cc35682b3022e49942fb840509ca428a159c27302650ac64378e3502762712104c9f103de4cf44fd928313b20c844cb416993ee05a4104836b13f508260b489f7091e27d449f911282d327f44fb81690412059c22d88f111e60c1c40c82e50dce0c4c4fa8845098e140488989fb272e4e1c43886cf0c46189427287230e52210c3ad888113e217dc1bb4209872227dc4fd83130a7a3c744cb416982d227dc41c89fa82d3123c0b48209056229fa104c9f70566131c1388aeb276a27dc28084c704e22bac16090b712ce059c104871882d305a44fb439786be01341b7438782e601340104385804233ec1b64105809a10b2048c12b0121006e00d80ac802f005c082438387420e121c0c3a1070d0dfe1d085d280430f84010436f87b200821b6c3db00410d9e1c1802086bf117c010435d878e00821abc3c900410d461e08020869b0ef40104343877600821a0c5c900410c6e2df8020852f0e0401042898b820082143c3d700410a0e2e3802084df0f3c010426987aa00820eec3c5004107161e68020837b13540104195873600820b9c4dd0041056636382470a8a128202cc0590636068429b40ef90961a0c0ea407f88c60082018c62f006101467568c371de500a608a801907c5005632a864720a9002e03f83bf079a0f24046834302ca4ff40248373257a294c46b86d50eb613d4005801505961c241f6401586e601249fe816506860f241e683bf257a294c46b800b0daa1d6c27c84f5224615040468d2d00fa357c00a826d246632dc216805101e6) (ReplayFast.packedGroup 6 0x1be037834e80cf055c0aa8907022e0b6c033806f85a20b3c81b406782ae05544838117069e0b6a030c167068a116c4b940159b12005454d904e808747ec08b4033801a059a015c31702ee014200dc2cd0a99001e120868d02cd000e7de80071eda000c11d40078006001c015929500360702015c0070006070c00dc02b1e5a00cc7d5856d00823e5439f8308800f451c001c02b1e5a00cc7d5856d00863d6c3218007003e3db407081e100c23ef43328fb90006039437a801a80c300ac021800700c20382003c0d51f7a00cc033802b0c8619fc04986731f724d5c7da802b1e5a00cc7d5804100863d6c7a392ff000e1f4494840338066010c015806f01c207bc7de406f806601bc030c67b00c101be01993fd1c32010c0158f2d1eb601840ed8e9501923b1c3a38f4709ae3ee42c881b68067018401580430066079c02fc5791c624e6c09c40338066076c7db81671f6a19147dc8fbd1bda013c02f8a530b3e06f425d81c1009a002a02fc02b1e5a15847ca85ad0b52017c02781db1f6e020c1c0857d08f63eec3a282b90c3d017e021802b1e5a079c74a8579281a1f5c3df802b1e5a00e4041838300a611ec07e8f0e8067010c015803306ca3ef2019c0430056190c7da8f5b009e076c7db85db006601bc97d805f00c63b1c7a392ff153d01be321802b03b63edc0198fb51e5a329c65481c500de036497f819f02f232e41488f8881b300ac7968fbd0ce63ee40ff888b0fa62f1a037c02b1e5a3ed42b080431eb6017c0318ec71e8e4bfc5cd403380863d6c2ed804f00563cb47da85611f2a386401981a10b9601bc3ed8fbb113e29cc3ce857d2232121c902813301061cfc14083b7032a008206ac6851f7900ae03081d700863e5409c8259005602de9e7811680cf3ed470c80b71f55010e02181cf00c1010e02180d500ce035e09f81e881ab072c030404380ce010c11f81cb00ce010c11f81cf1f7a024e7db81671d2a3cb401c8f950ce63ee42ec806f1f762a7422180878f3a04e2037c5670e8a2bec198404382ce019c74a8f9500863db48db8fb703963cb40378fb90bb23ef43428fb5010e4a4ca0881390fb6110c44f879d115a1d147dd4087812e45cc97f406f8ce63ef2021c21b0085019e0e680619eda010e00f89930446049a01bc0270a4d00be15482d3022d00ae7ad82d31ef9007e01b801f005600bc0c680db1e8d00be00f80fb005e097c021402b803e03ec017825f0056010e0218047a40a045a021c093005e007c07d8253266500ae00f80fb006e063401582211e9500ae01b802b003e03ec017825f1e12024c79c8f410bee0794130825310ba3d3c79e8f450ac61d1423f82d30d361af48c68aee805f007c01b802f031a068c79f402f803e00dc79d81911ec9007e049802b003e059c0178047008603840f2857500ce01bc78c821101d208b40308c9706963dda037c0d700ce00ac049804301c215d400f8167006e01bc8da808701aa1c347bb40d780ce010c01b8f4b1ee2062c7c640d5805600bc00f8093008603842ba816700de16441a9826f236a1bd40338037010e3d9c79d8f531eca3dd47b581f50bb6158c3a289430c0a3c2c44a82590e864ccc3ca8f62810f19547a3818b1f11019e049804301c200bc00f81670056019c38982311e3201be15d8bbd1ee619547e340678126010c070802f003e059c0158067040e3c6414c4067808600bc015871500ce09a407340678056024c02180e1005e32cc0374043803e059c1168042808f00dc015806703f5010e023892b01f200bc021802b0ade007c64c8c971eca49f47b68087050e3ddc38983930b99021e00f845902cd011e0178533012600ac0ef804704d232dc11f402f9c1a021c00fc093006e190c06a802f1c1604247098e0d1c12035c0c5892b1c22387413082531c42007c707402f81aa024c015802f0cee053c070831d0aea023406c81530a660c6c10c80ad0eb6099412d82f501dd054e335867706821c4438385bd25f62ed403240ef82ee0a5206cc02b2452149a017c0d5006e0a8401580d91256198c9fe80931eee3d8474c8fbd1f9e00bc7d940d98c86024c7cd8f611f9603bc13082531fa2007c7c040d580561a0c93e8e22812700dc015809302122c6441180d51c1a074c70e80d706aa387c32481670d06388a06bcdf11c1a036470c40d5812600dc0848b1901ae3cec06a8e8c81af06440c68f65012600ac01b81091632208c06b83551ee610d47478f6703a63dc42ec8f770e261a0c1bf835d1ed60b5c39f8745049e09846ae41098b9e03ee07d8187031a3c8a07dc03726963cea049c02b24520924015809301f60424389856b02a63c8c7b6817f06fe09bc7b580410ada0b843ec91d306f607d41fd87a91d1d05fe01587131e4615ac32186770cd63dc47b985d902fe4ff40fa417f80562a7402093fd1ed5054e01580fb0492024c08487130ad6060c796815302ce19dc3358f311e66176429393fd1e5615941fc9231112a21ac2c7840f0452064a0a9c64f0caa3ccc63d8f30821303e49288f2681f7092401b82a08127092401b82a1049203e401b8f3f00561c4c049856b1e8d024e015824901f200dc79f87131e76024c33b8c7b02ce193c7a640938056092407c80371e7e1c4c7908c91191e3cec0aa81e9063a3d2c049865502ce19ac7a685d9059611549c892210666)))) (q (q (ReplayFast.packedGroup 6 0xd9c046921d198a123c3648021003a095c02782cb051a008c0a781ab00cd008e054808d08e6058402a86f1004604ac10a8093022d008e6688022803b000400b81dd06ce041c90e808d08e600342d3827301da334400e811502ee0aac02a8023862e3ea2010c2731c61000600080a9015a01940068273005a00840d58528804309cc0168001117a02b40328059002e0d741ab800d00461ccc0108fc31f923cd42e587db10da07fc7e686711bd9008600b835706ba016403280ad04e600b4011843500e2059c1af8689018603d43a280211ee101c6139802d00db190c0e0402384e607041af86710186008a016c001117a15642a080a9015a019402c800d1f963cdc7e88f9b02ba1d143eb82e7060e0b340e48f6105a205dc7d44001805a003403281e9015a016400b835d06860d5c0ee853f012a190c1af80710cea1a2404480c3014e023c0b68079000205f456e804f02f601b414e82aa812b00340328094805b0034032802c815b0034032857d117a00b60168095847607a2042c2cd02ed01c60328059002e0d741ab800d06be00b406185410ab215f41368095010a02b43448071011d02b60f4812f0669021613680ad010a19d4344815d0fb609cc43681ff1f9d02b6042868902da04bc7e540858c8607a4097851d065a19c430f87db10da16d42c38084812b02240f48531025e0b3407a832d066a187c3eb82e7060e1d147df40898c8619d4344900b218a30ec8808e7d22ee440a000c0891d3a3adc745820f00010226106940f206100b600b835f0c86019402c835d06ae003445e8a5303d20044009802d0cea1a240608089011e4a443ed886d0a5e02542b085b50b0e441a04ac55b0b6a07fc2c2817d2061023e7698e2f01923a6a032c579011e22f4083809500ca15e445e801706be4c143a98170811f09cc02f4065802e02541af835700ca2f4c5e78011002602f4084406580ca005c04a835f0475019600b836708e602541af81670a1e15e402c835d06ae0774006808f0f5202b420f8065017e09ac08f810122f236b43a891d0817f04d481a907f1c923fbc80e90870812172a056c4730a1e1474095921d22f1023e00b809506be15e41ab800d0a5a1534015808e812b005c1ab84690d0219f406182730a3902167668e1f019e3dca037cf691c2a033c761406b81c22f4c0ef4065a762252433380e080b3005c1ae8357001a016400b835d06860d5c0ee800d00d6003400b81dd06ae0d0c1ae8065001a005c1ab835d03f205bc1a181dd02ce08b4037804e80cb0194344816f03f2013c29a806f9a9232f40d08bc880b3224c0d5805880d708ec344806586b20c140278ddb06762fca027c07d09190126239939b067900ae2038080802f005c04a802b009e0334024404f801a01941c183a703d101260158095001a01240278541074e14c2024c02b012a00340f481c70af2145433e808300924764296402b812a1a0434480bf00d601bc2be8487009e020c3188011002600aa035c00d00ca01ac0f3406f817e025400b8681001a01bc0f380850106014c0f840858a82072413980b880df025429980bf022e1a2400b80ad0cea0034042804f00de150c2ac810704e604cc0f1831704e248b480090e12056181c73440bf802e02fc03280cd84e6334205fc0170246051a056c17700ee02b400b80950c761a2405f84f900ee0214032804f05f615f4083848f05ee36ca05fc0770a1e00340568065009e36b42be8fd319860ba4083826c815b04dc02981070701029e1828c6d18c9025600b839880f330c45f980c918c5005e03c8579009e020c1c180110026012402984d3002e0204291802a81133acc77e80c91cf901e603c857d04ba013c040807904ba15f402781390a4604dc090808900220124015c0bd005502262be8082809f013c0414079801a331c03281e700d6331c0918539070101ae1c0838300261a72032c04f0701015637680ac80530c040b3402394f63b2476683291d9500861978745019e3b2a00ac35f02cd00360fb91810b02015404181bd02ca1ef4077800d0046502c01d807f068600540e18acc802b10d40838cc50d92096c486808d0a46005411d80c30a59005601081511256075c095800702a6130c0358029002900860a883e303ae02a40788019017e005617c80e51a6d003607791810b02015404181bd198a096c486810702ca1ef40a8815b001a005401084bf032a03c41f140158a4a3314364825b011a05441008079196e01940e18095002a075c0e58d3302ee0c5c15182f901f6022200ac0150d1d02566758153054601de0918176802b054449580cd09090036077858100aa460404181bd0a4a3314486810702ca1ef4137834d002a07bc00640158cee0252006c5250462096c046815101a2130c01482f9002a059c0a8800d0636030c05380771632006416482f915d60b8c07d40d184b6023426085931992003437981271b26054458c82c902ee045c58c82a304d60c5c03b80db01a240fa06dc2d30712392c06d909081f703ec81c41538bda16641b140efa302160402a8083037a331412d82731c62334458c80ee824f030c0534109847614b207dc1ad05e6045c16982d1211503e6344816681d325a408b40e780fe059a072cee7019e3962037c06f05b503660dc811681ab3604756406f80de098a049c09305de0b6a049c11705de) (ReplayFast.packedGroup 6 0x174188806914d60604074807680fb037c01480fe80bb073c3d48d170a5900a604087a9039e00a480e805d1d46421c01c820f046500a628f850d015e00043d481d3039e002c2d180290a5a3a8c1a88039010e016c3a8873f22ae02e403e9056817315840cf80f90be2442a03ec06300fa3eb40e882ca810f41bc2b08d5d06621f648e9837d1b921bf2040c001010e032c04081cf01724072040c039015e15843d481cf0312017488582330fa2082c8cd91db04e200a406a8115011244bc20e80808197000404387a9039e3a8a043c7a9010e032c757815f0fa2466c22080b91d3903e6078830681cf02dc291807e812704240368092818304249738042806f00dc14182890585024e060923f022501be2bc806f01260a3a06bc6cf0d5503462fb80328087035c021409181a241a2021c04301220c8455040438122042461780e70086289a073c4d11449024651380d713be2884048872d023a033c4e5409186320424005805f139601b46cf8bd70f62229c03980c7012200cc05085a30bee02dc038807f0eb64a0c291879d144a03e40a240d7944e144400589cb00da09cc073800317be0004a028a1e802b035c00a40df81be005207fc0ff0029016e02d8014826b07b400a400f801e0052099c3b9002903b60768014825b04d400a412794da005205cc0b9002902b60568014824b04fc00a40a7814e0052091cc8d0029047e0ba8014822f32ec00a4115a8520052046c08d0029044e09d80148203105c00a40f9a73e005206ed2810029033e8fb8014819b08ac00a40c79b0a005203bc077002901be037801480cf019c00a40c197d20052055cc590029024e9af80148123197c00a408fa6d20052044d4270029021e116801480db18a400a40658bf60052030d1990029016621d801480ab114c00a404988b60052022c65b002900ce32e80148063116400a402d844e0052015c06d0029008601580148033198400a400b806209cc00a8453049a0054117800b086a11640138525005a00c42868033088e114c50e8a27009a4b9c4ce832113be1bb401080710156006410491430709008600a86ed00a2116402680270a1a10d4097804500420e1c2b980530f3a012414480930112033c22a4045808a0822019c01508a62402005c01508b2114c02a804d1202002c019401da3160052005c015086a1164013800b255a015428680c100b2023c89a8091003a0c2c451828e80b3005422c843500b202ac0229043051e16448c54059802a116421a8209196e007408285710ade4baa02ac33f002900de73986c105120ad2019c01508a6116c030827b08b210d40198015006e2e7c13c822b154100de02686cf02e634143ab800b05260a3a019c015019a116413d804d0a1e10d401586cf02e6002c38987070a3208241c24031802a116c22c8453086a00dc5104015806600540fe824d0fca034a00ac03304e601945748a21064e28fc00a8435087a1134515821302e60e1c080807313a2088c05a8d9f152e2ac43d882af13ca037489e80a1010d00560018001006600c44e8801504462f5c02c8f7700e601542064065806609cc07c800300ca031c084c2290446264a032c0f9006609cc001801500ca016400f899280cb000c111806500b23dda07cc0f9064e114451383190932272a07cc0f908a2039a07cc03304e603e400f8993044601947bb40f9806609cc10d80e708a2000c063801500b303e402c80010a660c92073c9cb06722892063c03304e6030c0a18ebd01f23b42032c315016a000c47f80f911fa0284004403380660194288838f05b900ce1c7824d00660954073914f018e213c46f8de501a5031e3918725018e092a083c0851de500c64e88031145504060b98168803b190c00e40df8c86037a07fc64308d103ee11e811680c3190c03040f582b2045a03dc07b022d03ae075811680b7190c02d40f1859a1e8a007c643001d012e025811681df0bb408b40ed8c8603fa072c2cd05dd036e19b811681a3087408b409b859a026a067c3f1022d033632182e48193141c08b40c78a36059a060c6431f3102fe06381168173190c84140ad8c8608d2053c6430915025609281168127190c1c540918c8646d2047c64314c102363219178811323bc08b408185d6045a03fd08d022d01e6133811680ef190c1ca40718102045a037c6431999019e321921880cb4abc0b3405f8e6e045a02cc68702cd0156341816680a3048c08b404f848e045a016c643038500ae32181be805330c463180cb1aad008e8378e49075e41fa010c02706d9007624985930b99005e3498028800f134c13940018042000400e8523002e00ec03f835d000d00860168017000200ec00e80c30a4601fc286835703ba0084011804f005605da027c57900ee45e2016c017000200ec00e80c30a4601fc286835d06ae07740038021004601442968317043a048c469402397a604bc095809123a21d44245402188e62f4c03c40078c7a08ec003401d803a005c0ee8001159a02e403f803b0a1a0d0c1ab800d278a00843d1802303be01ac239802d025a47443a9823701da015418b804e80ab045418f84c2809f030c160806e805b11cc089848a8047076c02f402182464f3c5e9847312d2122a00ec017000201fc0b3803b06ba007431e82b6803b005c000807f047500060328017068607740008473052e)) (q (ReplayFast.packedGroup 6 0x47a00ec101008d0016002803c80370dd401e401980b200f200bc00f174d005600789a88023003c4eb400d8692011a004c00d002204940044011800600ec139400d824a000c01d8011008e00f400781090142241405a800d14cd00460078ab9001b09cc00f40079b26014402f804f00f214e404a80f48007011c01e810900aa000c0038015002204bc006812500b63a82008c015000e00440928047007a003c02a810920b6350c8398f15001a016c8358ea106d20fd41ff803f163240cc00b83a51105005e023814d023a0b6400c879b016602c43e3808b14921fb4086878e802b011c01e800700220154001810903b224ac0e9800d20b6350c8358ea120660da405180a508020fdc0a680171e2a402482180150036047416c80190f3602bc05987c7020a29241ba810d01ed006e01e800f001a41ac0d7825b0fda4ac483b88b50ad200a435f4019808e047488682d920cd005e01e80470212015400381d91a8a15ec001850f0072005c02f830d010a418200bc1d903a6096400ac047007a0154084903320b600bc8254007824a00f40078047002e015400181090a1e416c6a28feb002a011c01e80550212351428780070f52006409482051ba90066804809b00e1001e023803d0af20154084850f00d6077c003812f02564c14053875320f1005e0078047007a004402a80030212049482d906b1fd60da40a48041002e006481981df014204bc78a82e10fa21f5c8c487bf05ce0c1c186811d05b223ac0588789036604341f48a490f8e1c0c07e4019808e00f4007805502123fac82d8131008e00f4007810900aa1ea475083f7080217a47f58041029215b41b48d4320b6047400d82e11dba1f443eb87892356043452487c7018a1e6c43782d50e5e1cc4047904b10d200142c286b920ee15dc10b4017807a003c0238055021204947f58d4520b6000c287801583d241cc07080a9025e04ac78a88790fae0b9c072830680270c640234011807a011c02a81090a1e0c5415e80110026005400b8125007a011c00780550212416c83581311fd5005e092803d008e005402a8003021241ac1b480171d422e3c054812f1256371458c811b023202f478a9073203240cc02b803f029630aa00bc03d008e0154084906b06d2005405a83150146029402d81d32066053400b87cb1b32050408c810f0f2e1fc40da85d70bba03b483a842701d1005e01e804700aa042402d81d3206641ac20187b51156278403981bb0b4602b4022820320310056023803d016a0c5402a8003021204746a38b8f0f9602843da88ab13c201cc00a81bb003641ac02d85a3015a074c20180452032080c8194015807a011c02a8109004a06c486685a308060062009c0b5002d004605a8017008e00f41b980130142042402a8315057a000c287801109fa00548048579011a014c041874f02c609ca009c047007a01545c788fd09c6139c6f04011808e00f41b9810900aa0c5415e80030a1e004400a80a1006a2e3c47e83e521c500462878013002202f2009c013024202646d68bce802300445e78303013e01ba00bc03d008e042402a81251db9003e023803d012600f402a8047007a003c0328017021204946a84015801a005200bc73f00ee00740928047007a003c015810900c215bc2bc857b0a8e34ec17e80510a7201ec3e8918900fa2c4c03387a9002e148c75090711fd606ec052806301b2040a031c05700c608cc80c4017802e41fa03ec00f210e148c83a407b801e01ec291906b05c23faa03dd06f05c23fba033cd19001d00ae023800f00c215e42bd873f021200ac03387a91a7a007c7b58f531ee63c8c17e816b02bd00ae01580b680c300ac39f806100a201dc2a985e901f500ae01e804702120bf405583231ae9003e015873f001d00ae39f802b007a011c17e80510212019413983791f9500762f1801c80d3444401e405d805641e202dc03d1a5641ca023c047023a1cb406780d2809b144c365875a808f00f402380d30fca07f2023c04701a600f4016806d00aa144416e8d9f0ed6229c068807e8097168414f82e2808f00f4069813500aa048a021c05100be02dc06d80c8807b0934021803d04e6012c02682c509b6011c02786ed06b6364c12680510a7224044e5807b01de04040998079143a042c27a8cdc809b272c09389de8097093451280cd1339011e1268cad139500f601e80470096123c50f4047849a0304023404b81e609340268a21007a1424238929509b6240408480c1020202dc0258a1d0142277c01d81110f921b9c92784c9094a21643d880e309050136282824d011e21bc71a8113139500f6126830f144900e6094808c8053325478a40238a2e02ea00bc1cf0b46005c000906f03a63fbc2b090870b0e1ea4751803920be355c6ac802900ba40740c482750fa21f5c3ec87db23360b9c8e9886d1a823b84188809714d603a402d9089060e00f413f8022807b0df435a85b68053073c82f81d31fde168c00b8d571ab21ea40148013012e027477092350a5a01f421984ab097a00f40264029839e417c0e98fef0b46005c3d48069071a0c44770852d04e614cc0144069839e421c078827103a63fbc3d48ea30072355c6ac80e900b6422419887d1233601a480e81891a820bc414d8ee080d3073c3d480f11aae3564074807721b6370c296405d8b46073c00b8d571ab2) (q (ReplayFast.packedGroup 3 0x5400089d1001609cc05b80a106c2031a000c0090a22004c0008027001e030c044814300221dac00180bf00be01fc01b804d0a2e035c77980230926012a001c0090a22000400780110ed6050c0618013020d0006004801300064ab43b58001280a0014042801521a2006c4e740058006004c004812d0ed6024494182e2800700240188511000a2754036802d0022367c00187b1114e031c01980a10bee039c00ac11d0e5a033a008c005003a28ba007c03b0005002600880090062037403a80148013005c0058009003e0224061800f2169005e0928009002e04b407f805c802f012400c8016801f003c53d401f801e) (ReplayFast.packedGroup 1 0x4139800500060004096806910f6209c01080131f523ddc00682af010a002409e80bf000e03aa002c0090086045c001c00113a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35206 : (runProg 6 (evenMask 217) (s35206,get4 s35206 0) p35206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h16 h22 h63 h64 h76 h78 h79 h84 h87 h90 h94 h102 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35206 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3557,(R Z7467 u64 64),(R u1 Z3 1)⟩,⟨Z1160,(R (R (R Z5013 u12 12) u76 76) u102 102),Z1160,Z1160⟩,⟨Z1961,Z6048,Z1961,Z1961⟩,⟨(R Z2756 u22 22),Z6743,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3769,Z7682,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1385,(R Z5368 u84 84),Z1385,Z1385⟩,⟨Z2176,Z6214,Z2176,Z2176⟩,⟨Z2882,(R Z6883 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z492 78),(R (R (R Z4090 u12 12) u76 76) u102 102),(R Z7845 u64 64),(R u78 Z492 78)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5539 u87 87),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 Z2330 45),Z6396,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3077 u64 64),(R Z7169 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z988 u87 87),Z4684,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1771,Z5777,Z1771,Z1771⟩,⟨(R u113 Z2558 113),Z6552,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3313 u127 127),(R (R Z7352 u16 16) u64 64),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,Z7527,(R u65 Z27 65)⟩,⟨Z1208,(R (R (R Z5031 u12 12) u76 76) u102 102),Z1208,Z1208⟩,⟨Z2032,Z6080,Z2032,Z2032⟩,⟨Z2787,(R Z6777 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z247,Z3818,Z7742,Z247⟩,⟨Z1404,(R (R Z5392 u84 84) u102 102),Z1404,Z1404⟩,⟨(R u43 Z2223 43),(R (R Z6258 u16 16) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2921 113),Z6976,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4296 u84 84),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u63 Z1587 63),(R Z5578 u87 87),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨Z2480,Z6434,Z2480,Z2480⟩,⟨Z3104,(R Z7293 u16 16),Z3104,Z3104⟩⟩,⟨⟨Z1005,(R (R (R Z4946 u12 12) u76 76) u84 84),Z1005,Z1005⟩,⟨Z1837,(R Z5832 u102 102),Z1837,Z1837⟩,⟨Z2626,(R Z6594 u94 94),Z2626,Z2626⟩,⟨Z3333,(R Z7372 u16 16),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,(R Z7611 u64 64),(R u1 Z45 1)⟩,⟨(R Z1276 u26 26),(R (R Z5051 u12 12) u76 76),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u8 Z2056 8),Z6122,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6820 u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3859,(R (R Z7786 u64 64) u94 94),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1439 u12 12) u26 26),(R (R Z5420 u22 22) u87 87),(R (R Z1439 u12 12) u26 26),(R (R Z1439 u12 12) u26 26)⟩,⟨(R u107 Z2240 107),Z6308,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2973,(R (R Z7059 u16 16) u94 94),Z2973,Z2973⟩⟩,⟨⟨(R (R (R u15 Z749 15) u16 16) u47 47),(R Z4414 u87 87),(R (R (R u15 Z749 15) u16 16) u47 47),(R (R (R u15 Z749 15) u16 16) u47 47)⟩,⟨Z1630,(R Z5709 u102 102),Z1630,Z1630⟩,⟨(R u113 Z2507 113),Z6468,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3163,(R (R Z7311 u16 16) u94 94),Z3163,Z3163⟩⟩,⟨⟨(R Z1089 u87 87),(R (R (R Z4964 u12 12) u22 22) u76 76),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1870,Z5974,Z1870,Z1870⟩,⟨Z2662,Z6646,Z2662,Z2662⟩,⟨Z3418,(R Z7389 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,Z7661,(R u65 Z116 65)⟩,⟨(R u90 Z1348 90),(R (R Z5333 u84 84) u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2083,Z6162,Z2083,Z2083⟩,⟨(R Z2866 u64 64),(R (R Z6855 u64 64) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3885,(R Z7816 u64 64),(R (R u8 Z378 8) u16 16)⟩,⟨Z1489,(R (R Z5486 u22 22) u102 102),Z1489,Z1489⟩,⟨(R u45 Z2300 45),Z6360,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3009 43),(R Z7117 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4580,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R Z1673 u94 94),Z5741,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2526 49),Z6506,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R Z7331 u16 16) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z1143 u94 94),(R (R Z4995 u12 12) u76 76),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1888,Z6008,Z1888,Z1888⟩,⟨(R u49 Z2700 49),Z6692,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3501,Z7408,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3578,Z7479,(R u1 Z9 1)⟩,⟨Z1164,(R (R Z5017 u12 12) u76 76),Z1164,Z1164⟩,⟨Z1966,Z6056,Z1966,Z1966⟩,⟨Z2762,(R Z6765 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z206 1),Z3793,(R Z7687 u64 64),(R u1 Z206 1)⟩,⟨Z1390,(R Z5373 u84 84),Z1390,Z1390⟩,⟨Z2201,Z6226,Z2201,Z2201⟩,⟨Z2886,Z6895,Z2886,Z2886⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4095 u12 12) u76 76),(R Z7851 u64 64),(R u90 Z505 90)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5549 u87 87),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2335 45),Z6406,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3085,(R Z7174 u16 16),Z3085,Z3085⟩⟩,⟨⟨Z993,Z4704,Z993,Z993⟩,⟨(R Z1780 u102 102),(R Z5792 u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2577 49),Z6560,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3317,(R Z7356 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z7541,(R u65 Z32 65)⟩,⟨(R u8 Z1218 8),(R (R Z5036 u12 12) u76 76),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2041,Z6088,Z2041,Z2041⟩,⟨(R u63 Z2796 63),Z6783,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u78 Z281 78),Z3827,Z7755,(R u78 Z281 78)⟩,⟨Z1410,(R Z5398 u84 84),Z1410,Z1410⟩,⟨(R u107 Z2227 107),(R Z6272 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2937 113),Z6995,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4328 u22 22),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u63 (R u15 Z1591 15) 63),(R Z5655 u102 102),(R u63 (R u15 Z1591 15) 63),(R u63 (R u15 Z1591 15) 63)⟩,⟨(R Z2484 u110 110),Z6442,(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R Z7299 u16 16),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨Z1009,(R (R (R Z4950 u12 12) u76 76) u84 84),Z1009,Z1009⟩,⟨Z1849,Z5858,Z1849,Z1849⟩,⟨Z2645,Z6604,Z2645,Z2645⟩,⟨Z3372,(R (R Z7376 u16 16) u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,Z7635,(R u65 Z65 65)⟩,⟨(R u90 Z1283 90),(R (R Z5315 u22 22) u84 84),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2060,Z6132,Z2060,Z2060⟩,⟨Z2844,(R Z6828 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u8 Z354 8),Z3866,(R (R Z7795 u64 64) u94 94),(R u8 Z354 8)⟩,⟨(R u90 Z1452 90),(R Z5451 u22 22),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2244 43),Z6320,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u90 Z2982 90),(R Z7063 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4520,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5715,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z6474,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3179 u64 64),(R Z7315 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z1094 u87 87),(R (R (R Z4970 u12 12) u76 76) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1876,Z5982,Z1876,Z1876⟩,⟨Z2671,Z6660,Z2671,Z2671⟩,⟨Z3463,(R Z7393 u16 16),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,(R Z7666 u64 64),(R u65 Z126 65)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5352 u84 84),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R (R Z2099 u72 72) u102 102),Z6180,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2870,(R Z6862 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4062 u12 12) u22 22) u76 76),(R Z7826 u64 64),(R u1 Z414 1)⟩,⟨Z1505,(R Z5499 u22 22),Z1505,Z1505⟩,⟨(R u45 Z2311 45),(R Z6368 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3028 107),(R Z7139 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z936,Z4596,Z936,Z936⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5748,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),Z6516,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3301,(R Z7335 u16 16),Z3301,Z3301⟩⟩,⟨⟨(R Z1147 u94 94),(R (R Z4999 u12 12) u76 76),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u45 Z1898 45),Z6016,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2714 113),(R Z6700 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3517,Z7426,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3585,(R Z7488 u64 64),(R u65 Z19 65)⟩,⟨Z1168,(R (R Z5022 u12 12) u76 76),Z1168,Z1168⟩,⟨Z2006,Z6064,Z2006,Z2006⟩,⟨Z2773,(R Z6769 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z225 65),Z3799,Z7706,(R u65 Z225 65)⟩,⟨Z1394,(R Z5378 u84 84),Z1394,Z1394⟩,⟨Z2205,(R Z6240 u16 16),Z2205,Z2205⟩,⟨Z2890,(R Z6922 u16 16),Z2890,Z2890⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),(R (R Z4106 u12 12) u76 76),(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨(R u15 Z1578 15),(R (R Z5563 u87 87) u102 102),(R u15 Z1578 15),(R u15 Z1578 15)⟩,⟨Z2435,Z6418,Z2435,Z2435⟩,⟨Z3095,(R Z7183 u16 16),Z3095,Z3095⟩⟩,⟨⟨Z997,(R (R (R (R Z4937 u12 12) u22 22) u76 76) u84 84),Z997,Z997⟩,⟨(R u43 Z1789 43),Z5805,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2602 113),(R Z6574 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3322,(R (R Z7362 u16 16) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R Z7565 u64 64),(R u1 Z37 1)⟩,⟨(R Z1223 u22 22),(R (R Z5040 u12 12) u76 76),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2047,(R Z6098 u64 64),Z2047,Z2047⟩,⟨Z2810,Z6794,Z2810,Z2810⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3842,Z7763,(R u15 (R u8 Z302 8) 15)⟩,⟨Z1418,(R Z5405 u84 84),Z1418,Z1418⟩,⟨(R u107 Z2232 107),(R Z6288 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2949,(R Z7026 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R Z4352 u22 22),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5682 u102 102),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2491 49),Z6450,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u45 Z3125 45),(R Z7303 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z1064 u22 22),(R (R (R Z4956 u12 12) u22 22) u76 76),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1856,Z5954,Z1856,Z1856⟩,⟨Z2649,Z6616,Z2649,Z2649⟩,⟨Z3392,(R Z7381 u16 16),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3686,Z7647,(R u65 Z69 65)⟩,⟨Z1306,(R (R Z5323 u22 22) u84 84),Z1306,Z1306⟩,⟨(R u8 Z2064 8),Z6142,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2852,Z6834,Z2852,Z2852⟩⟩,⟨⟨(R u8 Z360 8),Z3875,(R Z7802 u64 64),(R u8 Z360 8)⟩,⟨Z1468,(R Z5460 u22 22),Z1468,Z1468⟩,⟨(R u43 Z2250 43),Z6340,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2987 90),(R (R Z7067 u16 16) u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4540,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,Z5723,Z1659,Z1659⟩,⟨(R u113 Z2516 113),Z6484,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3189,(R (R Z7319 u16 16) u64 64),Z3189,Z3189⟩⟩,⟨⟨Z1127,(R (R (R Z4974 u12 12) u76 76) u87 87),Z1127,Z1127⟩,⟨Z1880,Z5990,Z1880,Z1880⟩,⟨(R Z2678 u84 84),Z6674,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3488,(R (R Z7397 u16 16) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3759,Z7673,Z139⟩,⟨Z1360,(R Z5358 u84 84),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6188,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2874,Z6869,Z2874,Z2874⟩⟩,⟨⟨Z455,(R (R Z4077 u12 12) u76 76),Z7834,Z455⟩,⟨Z1510,(R Z5526 u87 87),Z1510,Z1510⟩,⟨(R u109 Z2321 109),Z6378,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3045 107),Z7149,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z959,(R Z4624 u102 102),Z959,Z959⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5762 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6532 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3305,(R Z7339 u16 16),Z3305,Z3305⟩⟩,⟨⟨Z1152,(R (R (R Z5004 u12 12) u76 76) u102 102),Z1152,Z1152⟩,⟨(R u109 Z1936 109),(R Z6025 u64 64),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2725 113),(R Z6715 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3524,Z7448,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3601,Z7506,(R u65 Z23 65)⟩,⟨Z1173,(R (R Z5026 u12 12) u76 76),Z1173,Z1173⟩,⟨(R Z2021 u47 47),Z6072,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R Z2783 u102 102),(R Z6773 u16 16),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3813,(R Z7733 u94 94),(R u65 Z233 65)⟩,⟨Z1399,(R Z5384 u84 84),Z1399,Z1399⟩,⟨(R u43 Z2214 43),(R Z6248 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2898 49),(R (R Z6931 u16 16) u64 64),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u45 (R u15 Z631 15) 45),(R (R Z4115 u12 12) u76 76),(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨(R u63 (R u15 Z1582 15) 63),(R Z5570 u87 87),(R u63 (R u15 Z1582 15) 63),(R u63 (R u15 Z1582 15) 63)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6426,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3100,Z7253,Z3100,Z3100⟩⟩,⟨⟨Z1001,(R (R (R Z4942 u12 12) u76 76) u84 84),Z1001,Z1001⟩,⟨(R u107 Z1818 107),(R Z5818 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2612 113),(R Z6584 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3326,(R (R Z7368 u16 16) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3652,Z7589,(R u1 Z41 1)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5045 u12 12) u76 76),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2051,Z6112,Z2051,Z2051⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z6805 u64 64),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u8 Z310 8),Z3848,(R Z7776 u94 94),(R u8 Z310 8)⟩,⟨(R (R Z1434 u12 12) u26 26),(R Z5410 u84 84),(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨(R u107 Z2236 107),Z6298,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2968 u26 26),(R Z7036 u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R Z4388 u87 87),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),Z5696,(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨(R u49 Z2496 49),(R Z6458 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 Z3150 109),(R Z7307 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1076,(R (R (R Z4960 u12 12) u22 22) u76 76),Z1076,Z1076⟩,⟨Z1863,Z5964,Z1863,Z1863⟩,⟨Z2653,Z6630,Z2653,Z2653⟩,⟨Z3412,(R Z7385 u16 16),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3710,(R Z7652 u94 94),(R u1 Z89 1)⟩,⟨(R u90 Z1341 90),(R (R Z5329 u84 84) u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u8 Z2068 8),Z6152,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2861 u64 64),(R Z6847 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u8 Z369 8),Z3881,(R Z7807 u64 64),(R u8 Z369 8)⟩,⟨Z1475,(R Z5475 u22 22),Z1475,Z1475⟩,⟨(R u107 Z2273 107),Z6352,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2992 90),(R Z7109 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z883,(R Z4560 u102 102),Z883,Z883⟩,⟨Z1669,Z5735,Z1669,Z1669⟩,⟨Z2522,(R Z6492 u64 64),Z2522,Z2522⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7324 u16 16),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨Z1134,(R (R Z4991 u12 12) u76 76),Z1134,Z1134⟩,⟨Z1884,Z6000,Z1884,Z1884⟩,⟨(R u49 Z2682 49),Z6684,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3495,Z7403,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3763,(R Z7677 u64 64),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1368,(R Z5363 u84 84),Z1368,Z1368⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6204,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2878,(R Z6873 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z4085 u12 12) u76 76),(R Z7841 u64 64),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1516 u94 94),(R Z5533 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2325 109),Z6386,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3067,Z7160,Z3067,Z3067⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z4640 u102 102),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1749,Z5769,Z1749,Z1749⟩,⟨(R u113 Z2554 113),Z6542,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3309,(R (R Z7344 u16 16) u94 94),Z3309,Z3309⟩⟩,⟨⟨Z1156,(R (R Z5008 u12 12) u76 76),Z1156,Z1156⟩,⟨Z1955,Z6036,Z1955,Z1955⟩,⟨Z2745,(R Z6732 u16 16),Z2745,Z2745⟩,⟨Z3545,(R Z7456 u94 94),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,Z7474,(R u1 Z4 1)⟩,⟨Z1161,(R (R Z5014 u12 12) u76 76),Z1161,Z1161⟩,⟨Z1962,Z6050,Z1962,Z1962⟩,⟨(R Z2757 u22 22),(R Z6747 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z194,Z3771,Z7683,Z194⟩,⟨Z1387,(R Z5369 u84 84),Z1387,Z1387⟩,⟨Z2177,Z6216,Z2177,Z2177⟩,⟨Z2883,(R Z6885 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R (R Z4092 u12 12) u76 76) u102 102),(R Z7847 u64 64),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5540 u87 87),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2331 45),(R Z6400 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3078 u64 64),Z7170,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z990,Z4688,Z990,Z990⟩,⟨Z1772,Z5779,Z1772,Z1772⟩,⟨Z2574,Z6554,Z2574,Z2574⟩,⟨(R Z3314 u127 127),(R (R Z7353 u16 16) u94 94),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,Z7528,(R u65 Z28 65)⟩,⟨(R u8 Z1209 8),(R (R (R Z5032 u12 12) u76 76) u102 102),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2034,Z6082,Z2034,Z2034⟩,⟨(R u63 Z2789 63),(R (R Z6778 u16 16) u64 64),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u8 Z251 8),Z3823,Z7744,(R u8 Z251 8)⟩,⟨Z1407,(R (R Z5393 u84 84) u102 102),Z1407,Z1407⟩,⟨(R u43 Z2224 43),(R (R Z6260 u16 16) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2924 113),(R Z6981 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4304 u84 84),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u63 (R u15 Z1588 15) 63),(R Z5579 u87 87),(R u63 (R u15 Z1588 15) 63),(R u63 (R u15 Z1588 15) 63)⟩,⟨Z2481,Z6436,Z2481,Z2481⟩,⟨Z3105,(R Z7295 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z1006,(R (R (R Z4947 u12 12) u76 76) u84 84),Z1006,Z1006⟩,⟨Z1838,(R Z5833 u102 102),Z1838,Z1838⟩,⟨Z2628,(R (R Z6597 u64 64) u94 94),Z2628,Z2628⟩,⟨Z3337,(R Z7373 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,Z7623,(R u65 Z62 65)⟩,⟨(R Z1278 u26 26),(R (R Z5052 u12 12) u76 76),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2057,Z6124,Z2057,Z2057⟩,⟨Z2840,Z6822,Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3860,(R Z7787 u94 94),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R u90 Z1440 90),(R (R (R Z5423 u22 22) u87 87) u102 102),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2241 107),Z6310,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2976 90),(R Z7060 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R (R u15 Z750 15) u47 47),(R Z4416 u87 87),(R (R u15 Z750 15) u47 47),(R (R u15 Z750 15) u47 47)⟩,⟨Z1636,Z5711,Z1636,Z1636⟩,⟨(R u113 Z2508 113),Z6469,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3165,(R Z7312 u16 16),Z3165,Z3165⟩⟩,⟨⟨(R Z1090 u87 87),(R (R (R Z4967 u12 12) u76 76) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1873,Z5976,Z1873,Z1873⟩,⟨Z2665,Z6648,Z2665,Z2665⟩,⟨Z3420,(R Z7390 u16 16),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,Z7662,(R u65 Z117 65)⟩,⟨(R u90 Z1349 90),(R (R Z5335 u84 84) u87 87),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2092,(R Z6166 u64 64),Z2092,Z2092⟩,⟨Z2867,Z6856,Z2867,Z2867⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3886,(R Z7817 u64 64),(R (R u8 Z379 8) u16 16)⟩,⟨Z1490,(R Z5494 u22 22),Z1490,Z1490⟩,⟨(R u45 Z2301 45),Z6362,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7128 u94 94),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u90 Z926 90),Z4584,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1674 u94 94),Z5743,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u49 Z2527 49),Z6508,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z7332 u16 16),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨Z1144,(R (R Z4996 u12 12) u76 76),Z1144,Z1144⟩,⟨Z1889,Z6010,Z1889,Z1889⟩,⟨(R u113 Z2708 113),Z6694,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3505,(R Z7410 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3581,(R Z7482 u64 64),(R u1 Z12 1)⟩,⟨Z1165,(R (R Z5018 u12 12) u76 76),Z1165,Z1165⟩,⟨Z1967,Z6058,Z1967,Z1967⟩,⟨Z2764,(R Z6766 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z211 1),Z3794,Z7689,(R u1 Z211 1)⟩,⟨Z1391,(R (R Z5374 u84 84) u102 102),Z1391,Z1391⟩,⟨(R Z2202 u110 110),(R Z6232 u64 64),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2887,(R Z6900 u64 64),Z2887,Z2887⟩⟩,⟨⟨Z512,(R (R Z4096 u12 12) u76 76),Z512,Z512⟩,⟨Z1572,(R Z5556 u87 87),Z1572,Z1572⟩,⟨(R u45 Z2337 45),Z6410,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3087,(R Z7176 u16 16),Z3087,Z3087⟩⟩,⟨⟨Z994,Z4712,Z994,Z994⟩,⟨Z1781,(R Z5793 u102 102),Z1781,Z1781⟩,⟨(R u49 Z2578 49),Z6562,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3318,(R Z7357 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R Z7545 u64 64),(R u65 Z34 65)⟩,⟨Z1219,(R (R Z5037 u12 12) u76 76),Z1219,Z1219⟩,⟨Z2043,Z6092,Z2043,Z2043⟩,⟨Z2797,Z6787,Z2797,Z2797⟩⟩,⟨⟨(R u78 Z290 78),Z3829,Z7756,(R u78 Z290 78)⟩,⟨Z1411,(R Z5399 u84 84),Z1411,Z1411⟩,⟨(R u107 Z2228 107),(R Z6276 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2942,(R (R Z7008 u64 64) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4338 u22 22) u102 102),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u63 (R u15 Z1592 15) 63),Z5660,(R u63 (R u15 Z1592 15) 63),(R u63 (R u15 Z1592 15) 63)⟩,⟨(R Z2485 u110 110),Z6444,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R Z7300 u16 16),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨Z1012,(R (R (R (R Z4952 u12 12) u22 22) u76 76) u87 87),Z1012,Z1012⟩,⟨Z1850,Z5860,Z1850,Z1850⟩,⟨Z2646,Z6606,Z2646,Z2646⟩,⟨Z3375,(R Z7377 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,Z7637,(R u65 Z66 65)⟩,⟨(R u90 Z1284 90),(R (R Z5317 u22 22) u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2061,(R Z6134 u94 94),Z2061,Z2061⟩,⟨Z2846,Z6831,Z2846,Z2846⟩⟩,⟨⟨(R u8 Z356 8),Z3868,(R (R Z7796 u64 64) u94 94),(R u8 Z356 8)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5452 u22 22),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u43 Z2245 43),Z6330,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2983,(R Z7064 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4524 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1656,Z5719,Z1656,Z1656⟩,⟨(R u113 Z2512 113),Z6476,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3181 u64 64),(R Z7316 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1122,(R (R (R (R Z4971 u12 12) u76 76) u87 87) u102 102),Z1122,Z1122⟩,⟨Z1877,Z5984,Z1877,Z1877⟩,⟨Z2675,Z6664,Z2675,Z2675⟩,⟨Z3464,(R (R Z7394 u16 16) u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,Z7667,(R u65 Z127 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5353 u84 84),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R Z2100 u72 72),Z6182,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2871,Z6863,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4065 u12 12) u76 76) u87 87),(R Z7829 u64 64),(R u1 Z420 1)⟩,⟨Z1506,(R Z5521 u87 87),Z1506,Z1506⟩,⟨(R (R u45 Z2312 45) u47 47),Z6372,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u107 Z3033 107),(R Z7142 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z941,Z4604,Z941,Z941⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5750,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2531 49),Z6518,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3302,(R Z7336 u16 16),Z3302,Z3302⟩⟩,⟨⟨Z1149,(R (R Z5000 u12 12) u76 76),Z1149,Z1149⟩,⟨(R u45 Z1899 45),Z6020,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2718 113),(R Z6708 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3519,Z7428,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7502,(R u65 Z20 65)⟩,⟨Z1169,(R (R Z5023 u12 12) u76 76),Z1169,Z1169⟩,⟨(R Z2017 u47 47),(R Z6066 u94 94),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2775,(R (R Z6770 u16 16) u94 94),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z226 65),Z3800,(R Z7711 u64 64),(R u65 Z226 65)⟩,⟨Z1395,(R Z5379 u84 84),Z1395,Z1395⟩,⟨(R Z2206 u110 110),(R Z6242 u16 16),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2891,(R Z6924 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4108 u12 12) u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u63 Z1579 63),(R Z5567 u87 87),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6420,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3096,(R Z7186 u16 16),Z3096,Z3096⟩⟩,⟨⟨Z998,(R (R (R (R Z4938 u12 12) u76 76) u84 84) u87 87),Z998,Z998⟩,⟨(R u43 Z1792 43),Z5807,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2603 113),(R Z6576 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3323,(R (R Z7363 u16 16) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,Z7572,(R u1 Z38 1)⟩,⟨Z1242,(R (R Z5042 u12 12) u76 76),Z1242,Z1242⟩,⟨Z2048,(R Z6100 u64 64),Z2048,Z2048⟩,⟨Z2816,Z6796,Z2816,Z2816⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3843,(R Z7767 u64 64),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1420,(R Z5406 u84 84),Z1420,Z1420⟩,⟨(R u107 Z2233 107),(R (R Z6290 u16 16) u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2957,(R Z7030 u64 64),Z2957,Z2957⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z4376 u87 87),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R (R Z1621 u79 79) u127 127),(R Z5684 u102 102),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R u49 Z2492 49),Z6452,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 Z3137 109),(R Z7304 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z1065 u22 22),(R (R (R Z4957 u12 12) u22 22) u76 76),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1858,Z5956,Z1858,Z1858⟩,⟨Z2650,Z6620,Z2650,Z2650⟩,⟨Z3393,(R (R Z7382 u16 16) u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3688,Z7648,(R u65 Z70 65)⟩,⟨(R u90 Z1335 90),(R (R Z5324 u22 22) u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u8 Z2065 8),Z6144,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2853,Z6840,Z2853,Z2853⟩⟩,⟨⟨(R u8 Z363 8),Z3876,Z7803,(R u8 Z363 8)⟩,⟨Z1471,(R Z5461 u22 22),Z1471,Z1471⟩,⟨(R u107 Z2269 107),(R Z6346 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2988 90),(R Z7081 u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4544,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1660,(R Z5727 u102 102),Z1660,Z1660⟩,⟨(R u113 Z2517 113),Z6486,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3195,(R Z7320 u16 16),Z3195,Z3195⟩⟩,⟨⟨Z1128,(R (R (R Z4975 u12 12) u76 76) u87 87),Z1128,Z1128⟩,⟨Z1881,Z5992,Z1881,Z1881⟩,⟨(R Z2679 u84 84),Z6676,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3489,Z7399,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z7674,Z141⟩,⟨Z1361,(R Z5359 u84 84),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6190,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2875,Z6870,Z2875,Z2875⟩⟩,⟨⟨Z459,(R (R Z4079 u12 12) u76 76),(R Z7836 u64 64),Z459⟩,⟨(R Z1513 u94 94),(R Z5529 u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2322 109),Z6380,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3047 u127 127),(R Z7151 u64 64),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z960,(R Z4630 u102 102),Z960,Z960⟩,⟨Z1731,(R Z5763 u102 102),Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R Z6534 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3306,(R Z7340 u16 16),Z3306,Z3306⟩⟩,⟨⟨Z1153,(R (R Z5005 u12 12) u76 76),Z1153,Z1153⟩,⟨(R Z1939 u102 102),(R Z6026 u64 64),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2726 113),Z6719,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3525,Z7449,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3602,Z7507,(R u65 Z24 65)⟩,⟨Z1201,(R (R Z5027 u12 12) u76 76),Z1201,Z1201⟩,⟨(R Z2022 u47 47),Z6074,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R Z2784 u102 102),(R Z6774 u16 16),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3814,(R Z7735 u94 94),(R u65 Z237 65)⟩,⟨Z1400,(R Z5385 u84 84),Z1400,Z1400⟩,⟨(R u43 Z2216 43),(R Z6252 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u49 Z2902 49),(R Z6945 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 (R u15 Z633 15) 45),(R (R Z4116 u12 12) u76 76),(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨(R u15 Z1584 15),(R Z5572 u87 87),(R u15 Z1584 15),(R u15 Z1584 15)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6428,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3101,(R (R Z7264 u64 64) u94 94),Z3101,Z3101⟩⟩,⟨⟨Z1002,(R (R (R Z4943 u12 12) u76 76) u84 84),Z1002,Z1002⟩,⟨(R u107 Z1819 107),(R Z5819 u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R Z6586 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3327,(R (R (R Z7369 u16 16) u64 64) u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3653,Z7593,(R u1 Z42 1)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R Z5047 u12 12) u76 76),(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨Z2052,Z6116,Z2052,Z2052⟩,⟨(R Z2836 u87 87),Z6810,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u15 Z320 15),Z3849,(R Z7777 u94 94),(R u15 Z320 15)⟩,⟨(R Z1435 u26 26),(R Z5413 u84 84),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2237 107),Z6300,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2970 u26 26),(R Z7053 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R (R Z4392 u87 87) u102 102),(R (R (R u15 Z746 15) u16 16) u47 47),(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨Z1625,Z5699,Z1625,Z1625⟩,⟨(R u49 Z2499 49),(R Z6460 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 Z3151 109),(R Z7308 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1077,(R (R (R Z4961 u12 12) u22 22) u76 76),Z1077,Z1077⟩,⟨Z1864,(R Z5968 u16 16),Z1864,Z1864⟩,⟨Z2654,Z6634,Z2654,Z2654⟩,⟨Z3413,(R Z7386 u16 16),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3712,(R Z7654 u94 94),(R u1 Z91 1)⟩,⟨(R u90 Z1342 90),(R (R Z5330 u84 84) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u8 Z2069 8),Z6154,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2863,(R Z6849 u94 94),Z2863,Z2863⟩⟩,⟨⟨(R u8 Z372 8),Z3882,Z7808,(R u8 Z372 8)⟩,⟨Z1477,(R (R Z5481 u22 22) u102 102),Z1477,Z1477⟩,⟨(R u107 Z2274 107),Z6354,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2993,Z7110,Z2993,Z2993⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4568,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1670,Z5736,Z1670,Z1670⟩,⟨(R u49 Z2523 49),Z6494,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7326 u16 16),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z1137,(R (R Z4992 u12 12) u76 76),Z1137,Z1137⟩,⟨Z1885,Z6002,Z1885,Z1885⟩,⟨(R u49 Z2688 49),(R Z6686 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3496,Z7405,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3764,Z7678,(R (R Z189 u72 72) u76 76)⟩,⟨Z1369,(R Z5364 u84 84),Z1369,Z1369⟩,⟨Z2155,Z6208,Z2155,Z2155⟩,⟨Z2879,Z6874,Z2879,Z2879⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4086 u12 12) u76 76),(R Z7842 u64 64),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1517 u94 94),(R Z5535 u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2326 109),Z6388,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3073 u64 64),(R Z7162 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z4644 u102 102),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1754,Z5772,Z1754,Z1754⟩,⟨(R u113 Z2555 113),Z6546,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3310,(R Z7345 u16 16),Z3310,Z3310⟩⟩,⟨⟨Z1157,(R (R Z5009 u12 12) u76 76),Z1157,Z1157⟩,⟨Z1956,(R Z6040 u16 16),Z1956,Z1956⟩,⟨Z2748,Z6736,Z2748,Z2748⟩,⟨Z3546,(R (R Z7460 u64 64) u94 94),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,Z7475,(R u1 Z5 1)⟩,⟨Z1162,(R (R Z5015 u12 12) u76 76),Z1162,Z1162⟩,⟨Z1964,Z6052,Z1964,Z1964⟩,⟨(R Z2759 u22 22),Z6758,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u1 Z195 1),Z3773,(R Z7684 u64 64),(R u1 Z195 1)⟩,⟨Z1388,(R Z5370 u84 84),Z1388,Z1388⟩,⟨Z2178,Z6218,Z2178,Z2178⟩,⟨Z2884,Z6889,Z2884,Z2884⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4093 u12 12) u76 76),(R Z7848 u64 64),(R u78 Z503 78)⟩,⟨(R (R Z1543 u14 14) u22 22),(R Z5544 u87 87),(R (R Z1543 u14 14) u22 22),(R (R Z1543 u14 14) u22 22)⟩,⟨(R u45 Z2332 45),Z6402,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3080,(R Z7171 u64 64),Z3080,Z3080⟩⟩,⟨⟨Z991,Z4696,Z991,Z991⟩,⟨(R Z1778 u102 102),(R Z5789 u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2575,Z6556,Z2575,Z2575⟩,⟨(R Z3315 u127 127),(R Z7354 u16 16),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,(R Z7534 u94 94),(R u65 Z29 65)⟩,⟨Z1210,(R (R (R Z5033 u12 12) u76 76) u102 102),Z1210,Z1210⟩,⟨Z2035,Z6084,Z2035,Z2035⟩,⟨(R u63 Z2792 63),Z6779,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u8 Z260 8),Z3825,Z7750,(R u8 Z260 8)⟩,⟨Z1408,(R (R Z5394 u84 84) u102 102),Z1408,Z1408⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6264 u16 16),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u113 Z2928 113),(R Z6992 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4306 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u15 Z1589 15),(R Z5581 u87 87),(R u15 Z1589 15),(R u15 Z1589 15)⟩,⟨(R Z2482 u110 110),Z6438,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R Z7296 u16 16),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨Z1007,(R (R (R Z4948 u12 12) u76 76) u84 84),Z1007,Z1007⟩,⟨Z1840,Z5838,Z1840,Z1840⟩,⟨Z2633,(R (R Z6598 u64 64) u94 94),Z2633,Z2633⟩,⟨Z3341,(R Z7374 u16 16),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R Z7626 u64 64),(R u65 Z63 65)⟩,⟨(R Z1279 u26 26),(R (R Z5054 u12 12) u76 76),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u8 Z2058 8),Z6126,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2841,Z6823,Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3861,(R (R Z7790 u64 64) u94 94),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u90 Z1443 90),(R (R Z5424 u22 22) u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2242,Z6312,Z2242,Z2242⟩,⟨Z2978,(R Z7061 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R u78 Z819 78),Z4492,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5713,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z6470,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3176,(R Z7313 u16 16),Z3176,Z3176⟩⟩,⟨⟨(R Z1091 u87 87),(R (R (R Z4968 u12 12) u76 76) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1874,Z5978,Z1874,Z1874⟩,⟨Z2666,Z6656,Z2666,Z2666⟩,⟨Z3460,(R (R Z7391 u16 16) u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,Z7663,(R u65 Z118 65)⟩,⟨(R u90 Z1353 90),(R (R Z5336 u84 84) u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z6168 u64 64),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2868,Z6857,Z2868,Z2868⟩⟩,⟨⟨Z406,(R (R (R Z4058 u12 12) u76 76) u84 84),Z7818,Z406⟩,⟨Z1503,(R Z5496 u22 22),Z1503,Z1503⟩,⟨(R u45 Z2309 45),Z6364,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u63 (R u43 Z3016 43) 63),Z7131,(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R u90 Z927 90),(R Z4589 u102 102),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1675 u94 94),Z5744,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u49 Z2528 49),Z6510,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z7333 u16 16),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z1145 u94 94),(R (R Z4997 u12 12) u76 76),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1890,Z6012,Z1890,Z1890⟩,⟨(R u113 Z2712 113),Z6696,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3506,Z7424,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3582,Z7483,(R u1 Z14 1)⟩,⟨Z1166,(R (R Z5019 u12 12) u76 76),Z1166,Z1166⟩,⟨Z1969,Z6060,Z1969,Z1969⟩,⟨Z2769,(R Z6767 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z213 1),Z3795,Z7693,(R u1 Z213 1)⟩,⟨Z1392,(R Z5375 u84 84),Z1392,Z1392⟩,⟨(R Z2203 u110 110),(R Z6236 u16 16),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2888,(R Z6918 u16 16),Z2888,Z2888⟩⟩,⟨⟨(R u43 (R u15 Z525 15) 43),(R (R Z4100 u12 12) u76 76),(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨(R u15 Z1575 15),(R Z5557 u87 87),(R u15 Z1575 15),(R u15 Z1575 15)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6412,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3089,(R Z7180 u16 16),Z3089,Z3089⟩⟩,⟨⟨Z995,Z4716,Z995,Z995⟩,⟨(R Z1782 u102 102),Z5797,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2579 49),(R Z6568 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3320,(R Z7358 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7552,Z35⟩,⟨(R u8 Z1220 8),(R (R Z5038 u12 12) u76 76),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2044,Z6094,Z2044,Z2044⟩,⟨(R u63 Z2802 63),Z6788,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3830,Z7759,(R (R Z296 u72 72) u102 102)⟩,⟨Z1412,(R Z5401 u84 84),Z1412,Z1412⟩,⟨(R u107 Z2229 107),(R Z6280 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2946,(R Z7015 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4340 u22 22) u102 102),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1599,Z5661,Z1599,Z1599⟩,⟨Z2486,(R Z6446 u64 64),Z2486,Z2486⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7301 u16 16),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨Z1042,(R (R (R Z4954 u12 12) u22 22) u76 76),Z1042,Z1042⟩,⟨Z1851,Z5863,Z1851,Z1851⟩,⟨Z2647,Z6608,Z2647,Z2647⟩,⟨Z3378,(R Z7378 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3683,Z7644,(R u65 Z67 65)⟩,⟨(R u90 Z1287 90),(R (R (R Z5319 u22 22) u84 84) u102 102),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u8 Z2062 8),(R Z6136 u94 94),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2847,Z6832,Z2847,Z2847⟩⟩,⟨⟨(R u8 Z357 8),Z3873,Z7797,(R u8 Z357 8)⟩,⟨Z1466,(R Z5454 u22 22),Z1466,Z1466⟩,⟨(R u43 Z2247 43),Z6332,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2984,(R Z7065 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4532,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1657,Z5721,Z1657,Z1657⟩,⟨(R u113 Z2513 113),Z6478,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3182 u64 64),(R Z7317 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1124,(R (R (R Z4972 u12 12) u76 76) u87 87),Z1124,Z1124⟩,⟨Z1878,Z5986,Z1878,Z1878⟩,⟨(R Z2676 u84 84),Z6666,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3465,(R Z7395 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,Z7668,(R u65 Z128 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5356 u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R (R Z2101 u72 72) u102 102),Z6184,(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2872,Z6864,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4068 u12 12) u76 76) u87 87),(R Z7832 u64 64),(R u1 Z423 1)⟩,⟨Z1507,(R Z5522 u87 87),Z1507,Z1507⟩,⟨(R u109 Z2319 109),Z6374,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3035 107),(R (R Z7144 u64 64) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z957,Z4612,Z957,Z957⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5759,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),Z6524,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3303,(R Z7337 u16 16),Z3303,Z3303⟩⟩,⟨⟨Z1150,(R (R Z5002 u12 12) u76 76),Z1150,Z1150⟩,⟨(R u109 Z1930 109),Z6022,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),(R Z6712 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3521,Z7429,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R Z7503 u94 94),(R u65 Z21 65)⟩,⟨Z1170,(R (R Z5024 u12 12) u76 76),Z1170,Z1170⟩,⟨(R Z2018 u47 47),(R Z6068 u94 94),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2778,(R Z6771 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z227 65),Z3810,Z7723,(R u65 Z227 65)⟩,⟨Z1397,(R Z5380 u84 84),Z1397,Z1397⟩,⟨(R u43 Z2212 43),(R Z6244 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2892,(R Z6926 u16 16),Z2892,Z2892⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4112 u12 12) u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u15 Z1580 15),(R Z5568 u87 87),(R u15 Z1580 15),(R u15 Z1580 15)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6422,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3098,Z7232,Z3098,Z3098⟩⟩,⟨⟨Z999,(R (R (R Z4940 u12 12) u76 76) u84 84),Z999,Z999⟩,⟨Z1807,Z5812,Z1807,Z1807⟩,⟨(R u113 Z2604 113),(R Z6578 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3324,(R (R Z7364 u16 16) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R Z7577 u64 64),(R u1 Z39 1)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R Z5043 u12 12) u76 76),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨Z2049,Z6102,Z2049,Z2049⟩,⟨Z2819,Z6800,Z2819,Z2819⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3845,(R Z7772 u94 94),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1422,(R Z5408 u84 84),Z1422,Z1422⟩,⟨(R u107 Z2234 107),(R (R Z6292 u16 16) u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2958,(R Z7033 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R Z4380 u87 87),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),(R Z5685 u102 102),(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨(R u49 Z2494 49),Z6454,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u109 Z3139 109),(R Z7305 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z1067 u22 22),(R (R (R (R Z4958 u12 12) u22 22) u76 76) u102 102),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1859,Z5960,Z1859,Z1859⟩,⟨Z2651,Z6624,Z2651,Z2651⟩,⟨Z3395,(R Z7383 u16 16),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,Z7649,(R u65 Z71 65)⟩,⟨(R u90 Z1336 90),(R (R Z5325 u22 22) u84 84),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2066,Z6148,Z2066,Z2066⟩,⟨Z2856,Z6842,Z2856,Z2856⟩⟩,⟨⟨(R u8 Z365 8),Z3878,Z7804,(R u8 Z365 8)⟩,⟨Z1473,(R Z5469 u22 22),Z1473,Z1473⟩,⟨(R u107 Z2270 107),(R Z6348 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2990 90),Z7099,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4548,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1661,(R Z5728 u102 102),Z1661,Z1661⟩,⟨(R u113 Z2518 113),Z6488,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3205 u110 110),(R Z7321 u16 16),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z1131,(R (R (R Z4976 u12 12) u76 76) u87 87),Z1131,Z1131⟩,⟨Z1882,(R Z5994 u94 94),Z1882,Z1882⟩,⟨(R Z2680 u84 84),Z6680,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3491,Z7401,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3761,Z7675,(R u8 Z160 8)⟩,⟨Z1362,(R Z5360 u84 84),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6194,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2876,Z6871,Z2876,Z2876⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),(R (R Z4082 u12 12) u76 76),Z7837,(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨(R Z1514 u94 94),(R Z5530 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2323 109),Z6382,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3052,Z7152,Z3052,Z3052⟩⟩,⟨⟨Z962,(R Z4632 u102 102),Z962,Z962⟩,⟨Z1742,(R Z5765 u102 102),Z1742,Z1742⟩,⟨(R u113 Z2552 113),(R Z6536 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3307,(R Z7341 u16 16),Z3307,Z3307⟩⟩,⟨⟨Z1154,(R (R Z5006 u12 12) u76 76),Z1154,Z1154⟩,⟨Z1949,(R Z6028 u64 64),Z1949,Z1949⟩,⟨Z2731,Z6725,Z2731,Z2731⟩,⟨Z3536,Z7450,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7511 u64 64),(R u65 Z25 65)⟩,⟨Z1206,(R (R (R Z5029 u12 12) u76 76) u102 102),Z1206,Z1206⟩,⟨Z2025,Z6076,Z2025,Z2025⟩,⟨(R Z2785 u102 102),(R Z6775 u16 16),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3816,(R Z7737 u94 94),(R u65 Z239 65)⟩,⟨Z1401,(R Z5387 u84 84),Z1401,Z1401⟩,⟨(R u43 Z2218 43),(R Z6256 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u49 Z2908 49),(R Z6958 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u45 (R u15 Z634 15) 45),(R Z4270 u84 84),(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨(R u63 Z1585 63),(R Z5573 u87 87),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨Z2478,Z6430,Z2478,Z2478⟩,⟨Z3102,(R Z7289 u64 64),Z3102,Z3102⟩⟩,⟨⟨Z1003,(R (R (R (R Z4944 u12 12) u76 76) u84 84) u102 102),Z1003,Z1003⟩,⟨(R u107 Z1827 107),(R Z5828 u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R Z6590 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3328,(R Z7370 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,(R (R Z7604 u64 64) u94 94),(R u1 Z43 1)⟩,⟨Z1254,(R (R Z5048 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u8 Z2053 8),Z6118,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R (R Z2837 u87 87) u127 127),Z6812,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3854,(R (R Z7781 u64 64) u94 94),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R (R Z1436 u12 12) u26 26),(R Z5415 u84 84),(R (R Z1436 u12 12) u26 26),(R (R Z1436 u12 12) u26 26)⟩,⟨(R u107 Z2238 107),Z6302,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2971 u26 26),(R Z7056 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R (R (R u15 Z747 15) u16 16) u47 47),(R Z4408 u87 87),(R (R (R u15 Z747 15) u16 16) u47 47),(R (R (R u15 Z747 15) u16 16) u47 47)⟩,⟨Z1626,Z5700,Z1626,Z1626⟩,⟨(R u49 Z2505 49),Z6464,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3153 u127 127),(R Z7309 u16 16),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z1078,(R (R (R Z4962 u12 12) u22 22) u76 76),Z1078,Z1078⟩,⟨Z1866,Z5970,Z1866,Z1866⟩,⟨Z2659,Z6638,Z2659,Z2659⟩,⟨Z3415,(R (R Z7387 u16 16) u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3713,(R Z7655 u94 94),(R u1 Z100 1)⟩,⟨(R u90 Z1343 90),(R (R Z5331 u84 84) u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2080,Z6156,Z2080,Z2080⟩,⟨(R Z2864 u64 64),(R Z6850 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3883,Z7812,(R (R u8 Z374 8) u16 16)⟩,⟨Z1480,(R (R Z5482 u22 22) u102 102),Z1480,Z1480⟩,⟨(R u107 Z2276 107),Z6356,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2999,Z7112,Z2999,Z2999⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4572,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1671,Z5739,Z1671,Z1671⟩,⟨(R u49 Z2524 49),Z6496,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3210 u94 94) u110 110),(R Z7327 u16 16),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨Z1140,(R (R Z4993 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1886,Z6005,Z1886,Z1886⟩,⟨(R u49 Z2694 49),(R Z6688 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3498,Z7406,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3765,Z7679,(R (R Z190 u72 72) u84 84)⟩,⟨Z1371,(R Z5366 u84 84),Z1371,Z1371⟩,⟨Z2172,Z6210,Z2172,Z2172⟩,⟨Z2880,(R Z6877 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),(R (R Z4087 u12 12) u76 76),Z7843,(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1523,(R Z5536 u87 87),Z1523,Z1523⟩,⟨(R u109 Z2327 109),Z6392,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3074 u64 64),(R Z7166 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z4676,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1755,Z5775,Z1755,Z1755⟩,⟨(R u113 Z2556 113),Z6548,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3311 u127 127),(R Z7347 u16 16),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩,⟨⟨Z1158,(R (R Z5010 u12 12) u76 76),Z1158,Z1158⟩,⟨Z1959,Z6044,Z1959,Z1959⟩,⟨Z2751,(R Z6739 u94 94),Z2751,Z2751⟩,⟨Z3547,Z7463,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,Z7476,(R u1 Z8 1)⟩,⟨Z1163,(R (R Z5016 u12 12) u76 76),Z1163,Z1163⟩,⟨Z1965,Z6054,Z1965,Z1965⟩,⟨(R Z2760 u22 22),(R Z6764 u16 16),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3774,(R Z7686 u64 64),(R u1 Z200 1)⟩,⟨Z1389,(R Z5371 u84 84),Z1389,Z1389⟩,⟨Z2195,Z6220,Z2195,Z2195⟩,⟨Z2885,Z6891,Z2885,Z2885⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4094 u12 12) u76 76),(R Z7850 u64 64),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5546 u87 87),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2334 45),Z6404,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3083,(R Z7172 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z992,Z4700,Z992,Z992⟩,⟨(R Z1779 u102 102),(R Z5791 u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2576 49),Z6558,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3316,(R Z7355 u16 16),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R (R Z7538 u64 64) u94 94),(R u65 Z30 65)⟩,⟨(R u8 Z1211 8),(R (R (R Z5034 u12 12) u76 76) u102 102),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2038,Z6086,Z2038,Z2038⟩,⟨(R u63 Z2795 63),Z6781,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3826,Z7754,(R (R Z272 u14 14) u22 22)⟩,⟨Z1409,(R (R Z5395 u84 84) u102 102),Z1409,Z1409⟩,⟨(R u107 Z2226 107),(R Z6270 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2934 113),Z6993,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4325 u22 22),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u63 Z1590 63),Z5653,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R Z2483 u110 110),Z6440,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨(R u45 Z3115 45),(R Z7297 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1008,(R (R (R Z4949 u12 12) u76 76) u84 84),Z1008,Z1008⟩,⟨Z1841,Z5845,Z1841,Z1841⟩,⟨Z2639,(R (R Z6600 u64 64) u94 94),Z2639,Z2639⟩,⟨Z3357,(R Z7375 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,(R Z7632 u64 64),(R u65 Z64 65)⟩,⟨(R u90 Z1281 90),(R (R (R Z5313 u22 22) u84 84) u87 87),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u8 Z2059 8),Z6130,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2843,Z6824,Z2843,Z2843⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3863,(R (R Z7793 u64 64) u94 94),(R (R Z352 u79 79) u87 87)⟩,⟨Z1446,(R (R Z5446 u22 22) u102 102),Z1446,Z1446⟩,⟨(R u43 Z2243 43),(R Z6316 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u90 Z2979 90),(R Z7062 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u79 79),Z4516,(R (R (R Z828 u72 72) u76 76) u79 79),(R (R (R Z828 u72 72) u76 76) u79 79)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5714,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z6472,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3177,(R Z7314 u16 16),Z3177,Z3177⟩⟩,⟨⟨Z1093,(R (R (R Z4969 u12 12) u76 76) u87 87),Z1093,Z1093⟩,⟨Z1875,Z5980,Z1875,Z1875⟩,⟨Z2668,Z6658,Z2668,Z2668⟩,⟨Z3462,(R Z7392 u16 16),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,Z7664,(R u65 Z125 65)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z5338 u84 84) u87 87),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R (R Z2098 u72 72) u102 102),Z6178,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2869,Z6858,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4060 u12 12) u76 76) u84 84),(R Z7822 u64 64),(R u1 Z408 1)⟩,⟨Z1504,(R Z5497 u22 22),Z1504,Z1504⟩,⟨(R u45 Z2310 45),(R Z6366 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7136 u64 64),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4592 u102 102),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1677 u94 94),Z5745,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2529 49),Z6514,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R (R Z7334 u16 16) u94 94),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨(R Z1146 u94 94),(R (R Z4998 u12 12) u76 76),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u45 Z1892 45),Z6014,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2713 113),(R Z6698 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3510,(R Z7425 u94 94),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3583,(R Z7485 u64 64),(R u1 Z18 1)⟩,⟨Z1167,(R (R (R Z5021 u12 12) u76 76) u102 102),Z1167,Z1167⟩,⟨Z1996,Z6062,Z1996,Z1996⟩,⟨Z2771,(R Z6768 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z221 65),Z3797,(R (R Z7704 u64 64) u94 94),(R u65 Z221 65)⟩,⟨Z1393,(R Z5376 u84 84),Z1393,Z1393⟩,⟨(R Z2204 u110 110),(R Z6238 u16 16),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2889,(R Z6920 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u43 (R u15 Z530 15) 43),(R (R Z4104 u12 12) u76 76),(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,⟨(R u63 Z1576 63),(R (R Z5561 u87 87) u102 102),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6414 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3090,(R Z7182 u16 16),Z3090,Z3090⟩⟩,⟨⟨Z996,Z4724,Z996,Z996⟩,⟨Z1784,Z5798,Z1784,Z1784⟩,⟨(R u49 Z2588 49),(R Z6572 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3321,(R (R Z7361 u16 16) u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R Z7560 u64 64),(R u1 Z36 1)⟩,⟨(R u8 Z1221 8),(R (R Z5039 u12 12) u76 76),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2046,Z6096,Z2046,Z2046⟩,⟨(R u63 Z2807 63),(R Z6792 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z300,Z3831,(R Z7762 u64 64),Z300⟩,⟨Z1413,(R Z5404 u84 84),Z1413,Z1413⟩,⟨(R u107 Z2230 107),(R Z6284 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2947,(R Z7021 u64 64),Z2947,Z2947⟩⟩,⟨⟨(R u78 Z708 78),(R Z4350 u22 22),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R (R Z1619 u79 79) u87 87),Z5678,(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u49 Z2490 49),(R Z6448 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 Z3124 45),(R Z7302 u16 16),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z1063 u22 22),(R (R (R Z4955 u12 12) u22 22) u76 76),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1853,Z5864,Z1853,Z1853⟩,⟨Z2648,Z6612,Z2648,Z2648⟩,⟨Z3380,(R Z7379 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,Z7646,(R u65 Z68 65)⟩,⟨Z1293,(R (R Z5321 u22 22) u84 84),Z1293,Z1293⟩,⟨Z2063,Z6140,Z2063,Z2063⟩,⟨Z2850,Z6833,Z2850,Z2850⟩⟩,⟨⟨(R u8 Z359 8),Z3874,Z7798,(R u8 Z359 8)⟩,⟨Z1467,(R Z5458 u22 22),Z1467,Z1467⟩,⟨(R u43 Z2248 43),Z6336,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2985 90),(R Z7066 u16 16),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4536,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1658,Z5722,Z1658,Z1658⟩,⟨(R u113 Z2515 113),Z6480,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3186,(R Z7318 u16 16),Z3186,Z3186⟩⟩,⟨⟨Z1125,(R (R (R Z4973 u12 12) u76 76) u87 87),Z1125,Z1125⟩,⟨Z1879,Z5988,Z1879,Z1879⟩,⟨(R Z2677 u84 84),(R Z6670 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3467,(R (R Z7396 u16 16) u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R Z7672 u64 64),(R u65 Z130 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5357 u84 84),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2102,Z6186,Z2102,Z2102⟩,⟨Z2873,(R Z6868 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4076 u12 12) u76 76),Z7833,(R u65 Z440 65)⟩,⟨Z1509,(R Z5525 u87 87),Z1509,Z1509⟩,⟨(R u109 Z2320 109),Z6376,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3041 107),Z7146,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z958,Z4616,Z958,Z958⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5761 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),Z6526,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3304,(R Z7338 u16 16),Z3304,Z3304⟩⟩,⟨⟨Z1151,(R (R Z5003 u12 12) u76 76),Z1151,Z1151⟩,⟨(R u109 Z1931 109),Z6024,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),Z6713,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3522,(R Z7433 u64 64),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3598,Z7504,(R u65 Z22 65)⟩,⟨Z1172,(R (R Z5025 u12 12) u76 76),Z1172,Z1172⟩,⟨(R Z2020 u47 47),Z6070,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z2781 u102 102),(R Z6772 u16 16),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3811,(R Z7729 u64 64),(R u65 Z232 65)⟩,⟨Z1398,(R (R Z5382 u84 84) u102 102),Z1398,Z1398⟩,⟨(R u43 Z2213 43),(R Z6246 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2893,(R Z6927 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z618,(R (R Z4113 u12 12) u76 76),Z618,Z618⟩,⟨(R u63 Z1581 63),(R Z5569 u87 87),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6424,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3099,(R Z7237 u64 64),Z3099,Z3099⟩⟩,⟨⟨Z1000,(R (R (R Z4941 u12 12) u76 76) u84 84),Z1000,Z1000⟩,⟨(R u107 Z1815 107),Z5814,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),(R Z6582 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3325,(R (R Z7365 u16 16) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R Z7587 u64 64),(R u1 Z40 1)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R Z5044 u12 12) u76 76),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z2050,(R Z6108 u16 16),Z2050,Z2050⟩,⟨(R Z2834 u127 127),Z6801,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3847,(R (R Z7775 u64 64) u94 94),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1431,(R Z5409 u84 84),Z1431,Z1431⟩,⟨(R u107 Z2235 107),Z6296,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2963,(R Z7035 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z4384 u87 87),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),Z5691,(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R u49 Z2495 49),Z6456,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 Z3141 109),(R (R Z7306 u16 16) u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z1068,(R (R (R Z4959 u12 12) u22 22) u76 76),Z1068,Z1068⟩,⟨Z1862,Z5962,Z1862,Z1862⟩,⟨Z2652,(R Z6628 u64 64),Z2652,Z2652⟩,⟨Z3399,(R Z7384 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z88,Z3708,(R Z7651 u64 64),Z88⟩,⟨(R u90 Z1337 90),(R (R Z5328 u84 84) u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u8 Z2067 8),Z6150,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2859,Z6843,Z2859,Z2859⟩⟩,⟨⟨(R u8 Z366 8),Z3880,Z7805,(R u8 Z366 8)⟩,⟨Z1474,(R (R Z5473 u22 22) u102 102),Z1474,Z1474⟩,⟨(R u107 Z2271 107),Z6350,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2991 90),Z7108,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4556,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1668,(R Z5729 u102 102),Z1668,Z1668⟩,⟨(R u113 Z2521 113),(R Z6490 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3207 u94 94) u110 110),(R (R Z7323 u16 16) u94 94),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨Z1133,(R (R (R Z4977 u12 12) u76 76) u87 87),Z1133,Z1133⟩,⟨Z1883,(R Z5996 u94 94),Z1883,Z1883⟩,⟨Z2681,Z6682,Z2681,Z2681⟩,⟨Z3493,(R Z7402 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3762,Z7676,(R Z165 u12 12)⟩,⟨Z1365,(R Z5361 u84 84),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6198 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2877,Z6872,Z2877,Z2877⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4084 u12 12) u76 76),(R Z7839 u64 64),(R (R Z481 u12 12) u14 14)⟩,⟨(R Z1515 u94 94),(R Z5532 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2324 109),Z6384,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3054,(R Z7157 u64 64),Z3054,Z3054⟩⟩,⟨⟨Z982,(R Z4636 u102 102),Z982,Z982⟩,⟨Z1748,(R Z5766 u102 102),Z1748,Z1748⟩,⟨(R u113 Z2553 113),Z6540,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3308,(R (R Z7342 u16 16) u64 64),Z3308,Z3308⟩⟩,⟨⟨Z1155,(R (R Z5007 u12 12) u76 76),Z1155,Z1155⟩,⟨Z1950,Z6032,Z1950,Z1950⟩,⟨Z2734,(R Z6730 u64 64),Z2734,Z2734⟩,⟨Z3540,(R Z7452 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,Z7526,(R u65 Z26 65)⟩,⟨(R u8 Z1207 8),(R (R (R Z5030 u12 12) u76 76) u102 102),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2026,Z6078,Z2026,Z2026⟩,⟨(R Z2786 u102 102),(R Z6776 u16 16),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z244,Z3817,(R (R Z7740 u64 64) u94 94),Z244⟩,⟨Z1403,(R (R Z5390 u84 84) u102 102),Z1403,Z1403⟩,⟨(R u43 Z2222 43),(R (R Z6257 u16 16) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2911 49),Z6972,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4274 u84 84),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u15 Z1586 15),(R Z5577 u87 87),(R u15 Z1586 15),(R u15 Z1586 15)⟩,⟨Z2479,Z6432,Z2479,Z2479⟩,⟨Z3103,(R Z7292 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z1004,(R (R (R Z4945 u12 12) u76 76) u84 84),Z1004,Z1004⟩,⟨(R u107 Z1828 107),(R Z5829 u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R Z6592 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3331,(R Z7371 u16 16),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3658,Z7606,(R u1 Z44 1)⟩,⟨(R Z1275 u26 26),(R (R Z5049 u12 12) u76 76),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2054,Z6120,Z2054,Z2054⟩,⟨(R (R Z2838 u87 87) u127 127),Z6819,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3858,(R Z7782 u94 94),(R (R Z348 u72 72) u79 79)⟩,⟨(R (R Z1437 u12 12) u26 26),(R (R Z5419 u22 22) u87 87),(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨(R u107 Z2239 107),Z6304,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2972 u26 26),(R Z7057 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R (R (R u15 Z748 15) u16 16) u47 47),(R Z4412 u87 87),(R (R (R u15 Z748 15) u16 16) u47 47),(R (R (R u15 Z748 15) u16 16) u47 47)⟩,⟨Z1627,Z5705,Z1627,Z1627⟩,⟨(R u113 Z2506 113),Z6466,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3158,(R Z7310 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z1088,(R (R (R Z4963 u12 12) u22 22) u76 76),Z1088,Z1088⟩,⟨Z1867,Z5972,Z1867,Z1867⟩,⟨Z2660,Z6640,Z2660,Z2660⟩,⟨Z3417,(R Z7388 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3715,(R (R Z7659 u64 64) u94 94),(R u65 Z115 65)⟩,⟨(R u90 Z1347 90),(R (R (R Z5332 u84 84) u87 87) u102 102),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2081,Z6160,Z2081,Z2081⟩,⟨(R Z2865 u64 64),(R Z6851 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3884,(R Z7814 u64 64),(R (R u8 Z377 8) u16 16)⟩,⟨Z1481,(R (R Z5483 u22 22) u102 102),Z1481,Z1481⟩,⟨(R u45 Z2299 45),Z6358,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z7115,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R Z906 u22 22),Z4576,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1672 u94 94),Z5740,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2525 49),Z6504,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7330 u16 16),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z1142 u94 94),(R (R (R Z4994 u12 12) u76 76) u102 102),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1887,Z6006,Z1887,Z1887⟩,⟨(R u49 Z2699 49),Z6690,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3500,Z7407,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3767,(R Z7681 u64 64),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1383,(R Z5367 u84 84),Z1383,Z1383⟩,⟨Z2175,Z6212,Z2175,Z2175⟩,⟨Z2881,(R Z6880 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4088 u12 12) u76 76),Z7844,(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5537 u87 87),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6394,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R Z3075 u64 64),Z7167,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z986 u84 84),Z4680,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1756,Z5776,Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z6550,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3312 u127 127),(R Z7348 u16 16),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩,⟨⟨Z1159,(R (R Z5012 u12 12) u76 76),Z1159,Z1159⟩,⟨Z1960,Z6046,Z1960,Z1960⟩,⟨Z2755,Z6742,Z2755,Z2755⟩,⟨Z3553,Z7464,Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35206 ok35206)
